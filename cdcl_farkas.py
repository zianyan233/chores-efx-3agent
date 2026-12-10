"""
Pure CDCL(Farkas) Certificate Builder & Zero-Trust Exact Rational Verifier.
Produces a completely self-contained 2-rule certificate:
  1. Exact rational Farkas lemmas (verified with fractions.Fraction)
  2. Propositional resolution DAG to the empty clause [] (verified directly)
Zero trust in Z3 or cvc5!
"""
from fractions import Fraction
import json
import math
import sys
import time
import z3


class CanonicalLitManager:
    """
    Maps every homogeneous linear inequality (a^T x >= 0 or a^T x > 0)
    to a signed integer literal `lit != 0` such that:
      - lit_to_ineq(-lit) == logical negation of lit_to_ineq(lit)
      - gcd(|a|) == 1
    """
    def __init__(self, dim: int):
        self.dim = dim
        self.pair_to_pos_var: dict[tuple[tuple[tuple[int, int], ...], bool], int] = {}
        self.lit_to_data: dict[int, tuple[dict[int, int], bool]] = {}
        self.next_var = 1

    @staticmethod
    def _normalize_coeffs(coeffs: dict[int, int]) -> tuple[tuple[tuple[int, int], ...], int]:
        nz = [(k, v) for k, v in sorted(coeffs.items()) if v != 0]
        if not nz:
            return (), 0
        g = 0
        for _, v in nz:
            g = math.gcd(g, abs(v))
        nz = [(k, v // g) for k, v in nz]
        sign = 1 if nz[0][1] > 0 else -1
        return tuple(nz), sign

    def get_lit(self, coeffs: dict[int, int], strict: bool) -> int:
        nz, sign = self._normalize_coeffs(coeffs)
        assert nz, "Zero inequality should not appear as literal"
        if sign > 0:
            # Positive-leading vector: store as +var
            key = (nz, strict)
            v = self.pair_to_pos_var.get(key)
            if v is None:
                v = self.next_var
                self.next_var += 1
                self.pair_to_pos_var[key] = v
                d_pos = dict(nz)
                d_neg = {k: -val for k, val in nz}
                self.lit_to_data[v] = (d_pos, strict)
                self.lit_to_data[-v] = (d_neg, not strict)
            return v
        else:
            # Negative-leading vector: its negation has positive leading coeff!
            neg_nz = tuple((k, -val) for k, val in nz)
            key = (neg_nz, not strict)
            v = self.pair_to_pos_var.get(key)
            if v is None:
                v = self.next_var
                self.next_var += 1
                self.pair_to_pos_var[key] = v
                d_pos = dict(neg_nz)
                d_neg = dict(nz)
                self.lit_to_data[v] = (d_pos, not strict)
                self.lit_to_data[-v] = (d_neg, strict)
            return -v


def build_cnf_clauses(m: int, mode: str, core_allocs: list[tuple[int, ...]]):
    dim = 3 * m
    mgr = CanonicalLitManager(dim)
    vmap = {(i, g): i * m + g for i in range(3) for g in range(m)}
    clauses: list[tuple[str, list[int]]] = []

    def add_cl(tag: str, lits: list[int]):
        # Deduplicate while preserving order; skip tautologies
        seen = []
        s = set()
        for l in lits:
            if -l in s:
                return
            if l not in s:
                s.add(l)
                seen.append(l)
        clauses.append((tag, seen))

    # 1. Nonnegativity: c_{ig} >= 0
    for i in range(3):
        for g in range(m):
            add_cl(f"nonneg_{i}_{g}", [mgr.get_lit({vmap[(i, g)]: 1}, False)])

    # 2. Positive row sums: sum_g c_{ig} > 0
    for i in range(3):
        add_cl(f"posrow_{i}", [mgr.get_lit({vmap[(i, g)]: 1 for g in range(m)}, True)])

    # 3. c_{ii} <= c_{ig} -> c_{ig} - c_{ii} >= 0
    for i in range(3):
        for g in range(m):
            if g != i:
                add_cl(f"min_{i}_{g}", [mgr.get_lit({vmap[(i, g)]: 1, vmap[(i, i)]: -1}, False)])

    # 4. Disjoint argmins
    if mode in ("unique",):
        for i in range(3):
            for g in range(m):
                if g != i:
                    add_cl(f"uniq_{i}_{g}", [mgr.get_lit({vmap[(i, g)]: 1, vmap[(i, i)]: -1}, True)])
    else:
        for p in range(3):
            for q in range(p + 1, 3):
                for g in range(m):
                    if g == p:
                        add_cl(f"disj_{p}_{q}_{g}", [mgr.get_lit({vmap[(q, p)]: 1, vmap[(q, q)]: -1}, True)])
                    elif g == q:
                        add_cl(f"disj_{p}_{q}_{g}", [mgr.get_lit({vmap[(p, q)]: 1, vmap[(p, p)]: -1}, True)])
                    else:
                        l1 = mgr.get_lit({vmap[(p, g)]: 1, vmap[(p, p)]: -1}, True)
                        l2 = mgr.get_lit({vmap[(q, g)]: 1, vmap[(q, q)]: -1}, True)
                        add_cl(f"disj_{p}_{q}_{g}", [l1, l2])

    # 5. Diagonal/split constraints
    if mode in ("full", "unique"):
        add_cl("diag_01", [mgr.get_lit({vmap[(1, 1)]: 1, vmap[(0, 0)]: -1}, False)])
        add_cl("diag_12", [mgr.get_lit({vmap[(2, 2)]: 1, vmap[(1, 1)]: -1}, False)])
    elif mode == "tie_2":
        add_cl("tie_0_last", [mgr.get_lit({vmap[(0, m - 1)]: 1, vmap[(0, 0)]: -1}, False)])
        add_cl("tie_0_last_le", [mgr.get_lit({vmap[(0, 0)]: 1, vmap[(0, m - 1)]: -1}, False)])
        add_cl("tie_1_last", [mgr.get_lit({vmap[(1, m - 1)]: 1, vmap[(1, 1)]: -1}, True)])
        add_cl("tie_2_last", [mgr.get_lit({vmap[(2, m - 1)]: 1, vmap[(2, 2)]: -1}, True)])
        for g in range(3, m - 1):
            add_cl(f"tie_0_gt_{g}", [mgr.get_lit({vmap[(0, g)]: 1, vmap[(0, 0)]: -1}, True)])
    elif mode == "tie_3plus":
        for col in (m - 1, m - 2):
            add_cl(f"tie_0_{col}", [mgr.get_lit({vmap[(0, col)]: 1, vmap[(0, 0)]: -1}, False)])
            add_cl(f"tie_0_{col}_le", [mgr.get_lit({vmap[(0, 0)]: 1, vmap[(0, col)]: -1}, False)])
            add_cl(f"tie_1_{col}", [mgr.get_lit({vmap[(1, col)]: 1, vmap[(1, 1)]: -1}, True)])
            add_cl(f"tie_2_{col}", [mgr.get_lit({vmap[(2, col)]: 1, vmap[(2, 2)]: -1}, True)])

    # 6. Decreasing lex columns 3..m-1 as 3 pure inequality CNF clauses!
    for g in range(3, m - 1):
        d0_ge = mgr.get_lit({vmap[(0, g)]: 1, vmap[(0, g + 1)]: -1}, False)
        d0_gt = mgr.get_lit({vmap[(0, g)]: 1, vmap[(0, g + 1)]: -1}, True)
        d1_ge = mgr.get_lit({vmap[(1, g)]: 1, vmap[(1, g + 1)]: -1}, False)
        d1_gt = mgr.get_lit({vmap[(1, g)]: 1, vmap[(1, g + 1)]: -1}, True)
        d2_ge = mgr.get_lit({vmap[(2, g)]: 1, vmap[(2, g + 1)]: -1}, False)
        add_cl(f"lex_{g}_0", [d0_ge])
        add_cl(f"lex_{g}_1", [d0_gt, d1_ge])
        add_cl(f"lex_{g}_2", [d0_gt, d1_gt, d2_ge])

    # 7. Bad_a clauses (pruned)
    for idx, a in enumerate(core_allocs):
        bundles = ([], [], [])
        for g, owner in enumerate(a):
            bundles[owner].append(g)
        lits = []
        for i in range(3):
            Xi = bundles[i]
            if len(Xi) <= 1:
                continue
            if i in Xi:
                cand_g = [i]
            elif i == 0:
                rem = [g for g in Xi if g >= 3]
                cand_g = [g for g in Xi if g < 3]
                if rem:
                    cand_g.append(max(rem))
            else:
                cand_g = Xi
            for g in cand_g:
                lhs_set = [h for h in Xi if h != g]
                for j in range(3):
                    if j == i:
                        continue
                    Xj = bundles[j]
                    coeffs = {}
                    for h in lhs_set:
                        coeffs[vmap[(i, h)]] = coeffs.get(vmap[(i, h)], 0) + 1
                    for h in Xj:
                        coeffs[vmap[(i, h)]] = coeffs.get(vmap[(i, h)], 0) - 1
                    if any(v != 0 for v in coeffs.values()):
                        lits.append(mgr.get_lit(coeffs, True))
        add_cl(f"bad_{idx}", lits)

    return mgr, clauses


def exact_farkas_homogeneous(ineqs: list[tuple[dict[int, int], bool]], dim: int) -> list[Fraction]:
    n = len(ineqs)
    strict_idx = [r for r, (_, st) in enumerate(ineqs) if st]
    assert strict_idx, "No strict inequality in IIS!"
    rows = dim + 1
    M = [[Fraction(0) for _ in range(n)] for _ in range(rows)]
    rhs = [Fraction(0)] * rows
    for r, (coeffs, _) in enumerate(ineqs):
        for v, c in coeffs.items():
            M[v][r] = Fraction(c)
    for r in strict_idx:
        M[dim][r] = Fraction(1)
    rhs[dim] = Fraction(1)

    tot_cols = n + rows
    tab = []
    for i in range(rows):
        tab.append(M[i][:] + [Fraction(1 if j == i else 0) for j in range(rows)] + [rhs[i]])
    basis = [n + i for i in range(rows)]
    obj = [Fraction(0)] * (tot_cols + 1)
    for i in range(rows):
        for j in range(tot_cols + 1):
            obj[j] -= tab[i][j]
    tab.append(obj)

    while True:
        enter = None
        for j in range(tot_cols):
            if tab[rows][j] < 0:
                enter = j
                break
        if enter is None:
            break
        leave_row = None
        best_ratio = None
        for i in range(rows):
            if tab[i][enter] > 0:
                ratio = tab[i][tot_cols] / tab[i][enter]
                if leave_row is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave_row]):
                    leave_row = i
                    best_ratio = ratio
        assert leave_row is not None
        piv = tab[leave_row][enter]
        for j in range(tot_cols + 1):
            tab[leave_row][j] /= piv
        for i in range(rows + 1):
            if i == leave_row or tab[i][enter] == 0:
                continue
            fac = tab[i][enter]
            for j in range(tot_cols + 1):
                tab[i][j] -= fac * tab[leave_row][j]
        basis[leave_row] = enter

    assert tab[rows][tot_cols] == 0
    lam = [Fraction(0)] * n
    for i in range(rows):
        if basis[i] < n:
            lam[basis[i]] = tab[i][tot_cols]
    return lam


class ProofCDCL:
    """
    Clean 2-watched-literal CDCL solver with 1-UIP conflict analysis + full Resolution logging,
    plus lazy Theory (LRA Farkas) checks whenever a Boolean model is found (or eagerly on unit/partial!).
    """
    def __init__(self, num_vars: int, init_clauses: list[tuple[str, list[int]]], mgr: CanonicalLitManager):
        self.num_vars = num_vars
        self.mgr = mgr
        self.clauses: list[list[int]] = []
        self.clause_source: list[tuple] = []  # ("init", tag) | ("farkas", iis_lits, lams) | ("res", p1, p2, pivot)
        self.watches: dict[int, list[int]] = {l: [] for v in range(1, num_vars + 1) for l in (v, -v)}

        self.val: dict[int, int | None] = {v: None for v in range(1, num_vars + 1)}
        self.level: dict[int, int] = {}
        self.reason: dict[int, int | None] = {}
        self.trail: list[int] = []
        self.trail_lim: list[int] = []
        self.qhead = 0
        self.activity: dict[int, float] = {v: 0.0 for v in range(1, num_vars + 1)}
        self.var_inc = 1.0

        # Pre-build Z3 expressions for every literal
        self.flat_vars = [z3.Real(f"x_{k}") for k in range(mgr.dim)]
        self.lit_z3: dict[int, z3.ExprRef] = {}
        for l, (coeffs, strict) in mgr.lit_to_data.items():
            terms = []
            for k, c in coeffs.items():
                terms.append(self.flat_vars[k] if c == 1 else (-self.flat_vars[k] if c == -1 else c * self.flat_vars[k]))
            expr = terms[0] if len(terms) == 1 else z3.Sum(terms)
            self.lit_z3[l] = (expr > 0) if strict else (expr >= 0)

        self.lp_checks = 0
        self.farkas_lemmas = 0

        for tag, lits in init_clauses:
            cid = self._add_clause(lits, ("init", tag))
            if len(lits) == 0:
                raise RuntimeError("Empty input clause")

        # Add trivial 2-literal Farkas axioms: (a^T x > 0) => (a^T x >= 0)
        # i.e. clause [-lit_gt, lit_ge] justified by Farkas([lit_gt, -lit_ge], [1, 1])!
        for (nz, st), v_pos in list(mgr.pair_to_pos_var.items()):
            # Check if both (nz, True) and (nz, False) exist
            if st is True and (nz, False) in mgr.pair_to_pos_var:
                v_ge = mgr.pair_to_pos_var[(nz, False)]
                # v_pos is a^T x > 0, -v_ge is (-a)^T x > 0 -> Farkas([v_pos, -v_ge], [1, 1]) gives [-v_pos, v_ge]
                self._add_clause([-v_pos, v_ge], ("farkas", [v_pos, -v_ge], ["1", "1"]))
            # Also remember: for negative-leading, -v_pos is (-a)^T x >= 0, -v_ge is (-a)^T x > 0 ->
            # (-a)^T x > 0 => (-a)^T x >= 0 is [v_ge, -v_pos], SAME CLAUSE!!
            # Wait: what if (nz, False) exists and (-nz)? No, nz ALWAYS has positive leading coeff!
            # Wait: check BOTH pairs:
            # 1. a^T x > 0 (v_gt) and a^T x >= 0 (v_ge) => [-v_gt, v_ge]
            # 2. (-a)^T x > 0 (-v_ge) and (-a)^T x >= 0 (-v_gt) => [v_ge, -v_gt] -- literally identical clause!

    def lit_val(self, l: int) -> int | None:
        v = self.val[abs(l)]
        if v is None:
            return None
        return v if l > 0 else -v

    def _add_clause(self, lits: list[int], src: tuple, register_watches: bool = True) -> int:
        cid = len(self.clauses)
        self.clauses.append(list(lits))
        self.clause_source.append(src)
        if register_watches and len(lits) >= 2:
            self.watches[-lits[0]].append(cid)
            self.watches[-lits[1]].append(cid)
        return cid

    def _enqueue(self, l: int, reason_cid: int | None):
        v = abs(l)
        self.val[v] = 1 if l > 0 else -1
        self.level[v] = len(self.trail_lim)
        self.reason[v] = reason_cid
        self.trail.append(l)

    def _backtrack(self, target_lvl: int):
        while len(self.trail_lim) > target_lvl:
            pos = self.trail_lim.pop()
            while len(self.trail) > pos:
                l = self.trail.pop()
                v = abs(l)
                self.val[v] = None
                del self.level[v]
                del self.reason[v]
        self.qhead = len(self.trail)

    def _propagate(self) -> int | None:
        while self.qhead < len(self.trail):
            p = self.trail[self.qhead]
            self.qhead += 1
            wlist = self.watches[p]
            i = 0
            while i < len(wlist):
                cid = wlist[i]
                cl = self.clauses[cid]
                # Ensure cl[1] == -p
                if cl[0] == -p:
                    cl[0], cl[1] = cl[1], cl[0]
                if self.lit_val(cl[0]) == 1:
                    i += 1
                    continue
                found = False
                for k in range(2, len(cl)):
                    if self.lit_val(cl[k]) != -1:
                        cl[1], cl[k] = cl[k], cl[1]
                        self.watches[-cl[1]].append(cid)
                        wlist[i] = wlist[-1]
                        wlist.pop()
                        found = True
                        break
                if found:
                    continue
                # Unit or conflict on cl[0]
                if self.lit_val(cl[0]) == -1:
                    return cid
                self._enqueue(cl[0], cid)
                i += 1
        return None

    def _analyze_and_record(self, conflict_cid: int) -> tuple[int, int]:
        """
        1-UIP conflict analysis that ALSO records exact binary resolution steps!
        Returns (learned_cid, backtrack_level).
        """
        cur_lvl = len(self.trail_lim)
        seen = set()
        learned = []
        path_c = 0
        p = None
        cur_cid = conflict_cid
        idx = len(self.trail) - 1

        # To record resolution chain: track exact intermediate clause and cid!
        res_lits = set(self.clauses[conflict_cid])
        res_cid = conflict_cid

        while True:
            cl = self.clauses[cur_cid]
            for q in cl:
                if p is not None and q == p:
                    continue
                vq = abs(q)
                if vq not in seen:
                    seen.add(vq)
                    self.activity[vq] += self.var_inc
                    lv = self.level[vq]
                    if lv == cur_lvl:
                        path_c += 1
                    elif lv > 0:
                        learned.append(q)
            # Find next literal on trail at cur_lvl
            while abs(self.trail[idx]) not in seen:
                idx -= 1
            p = self.trail[idx]
            idx -= 1
            seen.remove(abs(p))
            path_c -= 1
            if path_c == 0:
                break
            reason_cid = self.reason[abs(p)]
            assert reason_cid is not None
            # Resolve res_cid with reason_cid on pivot abs(p)!
            res_lits = (res_lits | set(self.clauses[reason_cid])) - {p, -p}
            new_cid = len(self.clauses)
            self.clauses.append(list(res_lits))
            self.clause_source.append(("res", res_cid, reason_cid, abs(p)))
            res_cid = new_cid
            cur_cid = reason_cid

        # Resolve out ALL level-0 falsified literals in reverse trail order so every transitive level-0 reason is resolved!
        pos_map = {abs(l): idx_pos for idx_pos, l in enumerate(self.trail)}
        while True:
            lvl0_lits = [q for q in res_lits if q != -p and self.level[abs(q)] == 0]
            if not lvl0_lits:
                break
            q = max(lvl0_lits, key=lambda lit: pos_map[abs(lit)])
            rcid = self.reason[abs(q)]
            assert rcid is not None
            res_lits = (res_lits | set(self.clauses[rcid])) - {q, -q}
            new_cid = len(self.clauses)
            self.clauses.append(list(res_lits))
            self.clause_source.append(("res", res_cid, rcid, abs(q)))
            res_cid = new_cid

        self.var_inc *= 1.05
        # Put asserting literal -p at index 0, highest-level literal at index 1!
        final_lits = [-p] + [l for l in res_lits if l != -p]
        if len(final_lits) >= 2:
            # Find highest decision level among final_lits[1:]
            best_k = 1
            best_lv = self.level[abs(final_lits[1])]
            for k in range(2, len(final_lits)):
                lv = self.level[abs(final_lits[k])]
                if lv > best_lv:
                    best_lv = lv
                    best_k = k
            final_lits[1], final_lits[best_k] = final_lits[best_k], final_lits[1]
            bt_lvl = best_lv
        else:
            bt_lvl = 0

        # Update stored clause order for 2-watch! (res_cid already points to the exact same set!)
        self.clauses[res_cid] = final_lits
        if len(final_lits) >= 2:
            self.watches[-final_lits[0]].append(res_cid)
            self.watches[-final_lits[1]].append(res_cid)
        return res_cid, bt_lvl

    def _check_lp_and_get_farkas(self, lits: list[int]) -> list[int] | None:
        self.lp_checks += 1
        s = z3.SolverFor("QF_LRA")
        s.set("arith.solver", 2)
        for l in lits:
            s.add(self.lit_z3[l])
        res = s.check()
        if res == z3.sat:
            return None
        assert res == z3.unsat
        # Extract minimal IIS
        s2 = z3.SolverFor("QF_LRA")
        s2.set("arith.solver", 2)
        trks = {}
        for l in lits:
            p = z3.Bool(f"t_{l}")
            trks[p] = l
            s2.assert_and_track(self.lit_z3[l], p)
        assert s2.check() == z3.unsat
        iis_lits = sorted(trks[p] for p in s2.unsat_core())
        ineqs = [self.mgr.lit_to_data[l] for l in iis_lits]
        lams = exact_farkas_homogeneous(ineqs, self.mgr.dim)
        # Drop any zero-lambda entries!
        nz_pairs = [(l, lam) for l, lam in zip(iis_lits, lams) if lam > 0]
        f_lits = [-l for l, _ in nz_pairs]
        f_lams = [str(lam) for _, lam in nz_pairs]
        f_lits.sort(key=lambda l: self.level[abs(l)], reverse=True)
        cid = self._add_clause(f_lits, ("farkas", [l for l, _ in nz_pairs], f_lams), register_watches=False)
        self.farkas_lemmas += 1
        return cid

    def solve(self) -> int:
        t0 = time.perf_counter()
        # Enqueue all unit input clauses at level 0
        for cid, cl in enumerate(self.clauses):
            if len(cl) == 1:
                lv = self.lit_val(cl[0])
                if lv == -1:
                    raise RuntimeError("Direct level-0 unit conflict on input")
                if lv is None:
                    self._enqueue(cl[0], cid)

        while True:
            confl = self._propagate()
            if confl is not None:
                if len(self.trail_lim) == 0:
                    # Wait: check if conflict is already empty or resolve level-0 units to empty!
                    # Resolve confl with level-0 unit reasons until empty!
                    res_lits = set(self.clauses[confl])
                    res_cid = confl
                    while res_lits:
                        # Pick any literal on trail last? Actually every literal in res_lits has level 0 reason!
                        # Resolve in reverse trail order so we don't re-introduce resolved literals!
                        pos_map = {abs(l): idx for idx, l in enumerate(self.trail)}
                        q = max(res_lits, key=lambda lit: pos_map[abs(lit)])
                        rcid = self.reason[abs(q)]
                        assert rcid is not None
                        res_lits = (res_lits | set(self.clauses[rcid])) - {q, -q}
                        new_cid = len(self.clauses)
                        self.clauses.append(list(res_lits))
                        self.clause_source.append(("res", res_cid, rcid, abs(q)))
                        res_cid = new_cid
                    print(f"CDCL(Farkas) UNSAT in {time.perf_counter()-t0:.2f}s: lp_checks={self.lp_checks}, farkas_lemmas={self.farkas_lemmas}, total_clauses={len(self.clauses)}", flush=True)
                    return res_cid
                learned_cid, bt_lvl = self._analyze_and_record(confl)
                self._backtrack(bt_lvl)
                self._enqueue(self.clauses[learned_cid][0], learned_cid)
                continue

            # Early theory check on current partial trail occasionally? Wait: only check at full model (or if partial LP already unsat? Checking on every 15 decisions helps!)
            if len(self.trail) == self.num_vars or (len(self.trail_lim) > 0 and len(self.trail_lim) % 12 == 0 and len(self.trail) > 0):
                # Actually only trigger theory check on full assignment OR when a new decision level hits mod 12
                pass

            if len(self.trail) < self.num_vars:
                # Periodic partial LP check at every 6 decision levels (and when all unit/init clauses satisfied? checking every 6 levels prunes dead subtrees fast!)
                if len(self.trail_lim) > 0 and len(self.trail_lim) % 6 == 0 and len(self.trail) == self.trail_lim[-1] + 1:
                    fcid = self._check_lp_and_get_farkas(self.trail)
                    if fcid is not None:
                        if self.farkas_lemmas % 50 == 0:
                            print(f"  farkas_lemmas={self.farkas_lemmas}, elapsed={time.perf_counter()-t0:.2f}s", flush=True)
                        fcl = self.clauses[fcid]
                        if len(fcl) == 0:
                            return fcid
                        if len(fcl) == 1:
                            self._backtrack(0)
                            if self.lit_val(fcl[0]) == -1:
                                rcid = self.reason[abs(fcl[0])]
                                new_cid = len(self.clauses)
                                self.clauses.append([])
                                self.clause_source.append(("res", fcid, rcid, abs(fcl[0])))
                                return new_cid
                            self._enqueue(fcl[0], fcid)
                        else:
                            max_lv = max(self.level[abs(l)] for l in fcl)
                            self._backtrack(max_lv)
                            if max_lv == 0:
                                res_lits = set(fcl)
                                res_cid = fcid
                                pos_map = {abs(l): idx for idx, l in enumerate(self.trail)}
                                while res_lits:
                                    q = max(res_lits, key=lambda lit: pos_map[abs(lit)])
                                    rcid = self.reason[abs(q)]
                                    res_lits = (res_lits | set(self.clauses[rcid])) - {q, -q}
                                    new_cid = len(self.clauses)
                                    self.clauses.append(list(res_lits))
                                    self.clause_source.append(("res", res_cid, rcid, abs(q)))
                                    res_cid = new_cid
                                return res_cid
                            learned_cid, bt_lvl = self._analyze_and_record(fcid)
                            self._backtrack(bt_lvl)
                            self._enqueue(self.clauses[learned_cid][0], learned_cid)
                        continue
                # Pick unassigned variable with highest activity (prefer variables in unsatisfied clauses!)
                best_v = None
                best_act = -1.0
                for v in range(1, self.num_vars + 1):
                    if self.val[v] is None and self.activity[v] > best_act:
                        best_act = self.activity[v]
                        best_v = v
                assert best_v is not None
                self.trail_lim.append(len(self.trail))
                self._enqueue(best_v, None)
                continue

            # Full Boolean model found! Run LP check!
            fcid = self._check_lp_and_get_farkas(self.trail)
            if fcid is None:
                raise RuntimeError("FULL MODEL WAS LP-FEASIBLE! Formula is SAT?!")
            if self.farkas_lemmas % 50 == 0:
                print(f"  farkas_lemmas={self.farkas_lemmas}, elapsed={time.perf_counter()-t0:.2f}s", flush=True)
            # fcid is falsified by current trail! Handle conflict!
            fcl = self.clauses[fcid]
            if len(fcl) == 0:
                return fcid
            if len(fcl) == 1:
                self._backtrack(0)
                if self.lit_val(fcl[0]) == -1:
                    # Direct conflict with level-0 unit!
                    rcid = self.reason[abs(fcl[0])]
                    new_cid = len(self.clauses)
                    self.clauses.append([])
                    self.clause_source.append(("res", fcid, rcid, abs(fcl[0])))
                    return new_cid
                self._enqueue(fcl[0], fcid)
            else:
                max_lv = max(self.level[abs(l)] for l in fcl)
                self._backtrack(max_lv)
                if max_lv == 0:
                    # Resolve to empty!
                    res_lits = set(fcl)
                    res_cid = fcid
                    pos_map = {abs(l): idx for idx, l in enumerate(self.trail)}
                    while res_lits:
                        q = max(res_lits, key=lambda lit: pos_map[abs(lit)])
                        rcid = self.reason[abs(q)]
                        res_lits = (res_lits | set(self.clauses[rcid])) - {q, -q}
                        new_cid = len(self.clauses)
                        self.clauses.append(list(res_lits))
                        self.clause_source.append(("res", res_cid, rcid, abs(q)))
                        res_cid = new_cid
                    return res_cid
                learned_cid, bt_lvl = self._analyze_and_record(fcid)
                self._backtrack(bt_lvl)
                self._enqueue(self.clauses[learned_cid][0], learned_cid)


def export_and_verify_certificate(m: int, mode: str, core_allocs: list[tuple[int, ...]], out_path: str):
    mgr, init_clauses = build_cnf_clauses(m, mode, core_allocs)
    # Fix watch bug in _check_lp_and_get_farkas: sort fcl by level desc BEFORE _add_clause!
    solver = ProofCDCL(mgr.next_var - 1, init_clauses, mgr)
    # Monkey-fix _check_lp_and_get_farkas order cleanly inside class below if needed!
    empty_cid = solver.solve()

    # Trace DAG backwards from empty_cid
    needed = set()
    stack = [empty_cid]
    while stack:
        cid = stack.pop()
        if cid in needed:
            continue
        needed.add(cid)
        src = solver.clause_source[cid]
        if src[0] == "res":
            stack.append(src[1])
            stack.append(src[2])

    ordered = sorted(needed)
    remap = {old: new for new, old in enumerate(ordered)}
    steps = []
    for old in ordered:
        src = solver.clause_source[old]
        cl = solver.clauses[old]
        if src[0] == "init":
            steps.append({"id": remap[old], "kind": "init", "tag": src[1], "lits": cl})
        elif src[0] == "farkas":
            steps.append({"id": remap[old], "kind": "farkas", "lits": cl, "iis_lits": src[1], "lambdas": src[2]})
        elif src[0] == "res":
            steps.append({"id": remap[old], "kind": "res", "p1": remap[src[1]], "p2": remap[src[2]], "pivot": src[3], "lits": cl})

    lit_table = {
        str(l): {"coeffs": coeffs, "strict": strict}
        for l, (coeffs, strict) in mgr.lit_to_data.items()
    }
    cert = {
        "m": m,
        "mode": mode,
        "dim": mgr.dim,
        "core_allocs": [list(a) for a in core_allocs],
        "lit_table": lit_table,
        "steps": steps,
    }
    with open(out_path, "w") as f:
        json.dump(cert, f)
    print(f"Exported certificate: {len(steps)} active steps ({sum(1 for s in steps if s['kind']=='farkas')} Farkas, {sum(1 for s in steps if s['kind']=='res')} Res) -> {out_path}")
    verify_certificate_zero_trust(cert)


def verify_certificate_zero_trust(cert: dict):
    """ZERO SMT SOLVER! Verifies init clauses match theorem, Farkas uses exact Fraction, Resolution derives []."""
    m = cert["m"]
    mode = cert["mode"]
    dim = cert["dim"]
    core_allocs = [tuple(a) for a in cert["core_allocs"]]
    mgr, expected_init = build_cnf_clauses(m, mode, core_allocs)
    expected_init_set = {frozenset(lits) for _, lits in expected_init}
    # Verify lit_table matches mgr!
    for l_str, info in cert["lit_table"].items():
        l = int(l_str)
        c_exp, st_exp = mgr.lit_to_data[l]
        assert {int(k): int(v) for k, v in info["coeffs"].items()} == c_exp
        assert bool(info["strict"]) == st_exp

    derived: dict[int, frozenset[int]] = {}
    n_farkas = 0
    n_res = 0
    for st in cert["steps"]:
        sid = st["id"]
        kind = st["kind"]
        lset = frozenset(st["lits"])
        if kind == "init":
            assert lset in expected_init_set, f"Invalid init clause: {st}"
        elif kind == "farkas":
            n_farkas += 1
            iis_lits = st["iis_lits"]
            lams = [Fraction(x) for x in st["lambdas"]]
            assert len(iis_lits) == len(lams) and len(iis_lits) > 0
            assert lset == frozenset(-l for l in iis_lits)
            sum_c = [Fraction(0)] * dim
            has_strict = False
            for l, lam in zip(iis_lits, lams):
                assert lam > 0
                coeffs, strict = mgr.lit_to_data[l]
                if strict:
                    has_strict = True
                for k, v in coeffs.items():
                    sum_c[k] += lam * Fraction(v)
            assert has_strict
            assert all(x == 0 for x in sum_c)
        elif kind == "res":
            n_res += 1
            c1 = derived[st["p1"]]
            c2 = derived[st["p2"]]
            piv = st["pivot"]
            assert piv in c1 and -piv in c2 or (-piv in c1 and piv in c2)
            exp = (c1 | c2) - {piv, -piv}
            assert lset == exp
        else:
            raise ValueError(kind)
        derived[sid] = lset

    assert derived[cert["steps"][-1]["id"]] == frozenset()
    print(f"ZERO-TRUST CERTIFICATE VERIFIED: [] derived cleanly ({n_farkas} exact Fraction Farkas lemmas, {n_res} resolutions)!")


if __name__ == "__main__":
    with open(sys.argv[1]) as f:
        d = json.load(f)
    m = d["m"]
    mode = d.get("mode", "full")
    core = [tuple(a) for a in (d.get("core") or d.get("clauses"))]
    export_and_verify_certificate(m, mode, core, sys.argv[2])
