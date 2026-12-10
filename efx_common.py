import ctypes
from fractions import Fraction
import math
import os
import platform
import random
import z3

_DIR = os.path.dirname(os.path.abspath(__file__))
_LIB = None


def _get_lib():
    global _LIB
    if _LIB is not None:
        return _LIB
    ext = ".dylib" if platform.system() == "Darwin" else ".so"
    lib_path = os.path.join(_DIR, f"libefx{ext}")
    if not os.path.exists(lib_path):
        raise FileNotFoundError(f"Missing compiled EFX oracle library: {lib_path}")
    lib = ctypes.CDLL(lib_path)
    lib.find_efx_allocations.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_double,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_int),
    ]
    lib.find_efx_allocations.restype = ctypes.c_int
    lib.find_exact_efx_int64.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int),
    ]
    lib.find_exact_efx_int64.restype = ctypes.c_int
    _LIB = lib
    return _LIB


def decode_alloc(code: int, m: int) -> tuple[int, ...]:
    res = []
    for _ in range(m):
        res.append(code % 3)
        code //= 3
    return tuple(res)


def encode_alloc(a: tuple[int, ...] | list[int]) -> int:
    code = 0
    p3 = 1
    for v in a:
        code += v * p3
        p3 *= 3
    return code


def is_efx_exact(C: list[list[Fraction]], a: tuple[int, ...]) -> bool:
    """Direct Definition 1 (arXiv:2609.10585 eq. (1)) EFX check with exact Fraction."""
    m = len(a)
    bundles = ([], [], [])
    for g, owner in enumerate(a):
        bundles[owner].append(g)
    for i in range(3):
        Xi = bundles[i]
        if not Xi:
            continue
        sum_i = sum(C[i][g] for g in Xi)
        for j in range(3):
            sum_j = sum(C[i][g] for g in bundles[j])
            for g in Xi:
                if sum_i - C[i][g] > sum_j:
                    return False
    return True


def exact_efx_slack(C: list[list[Fraction]], a: tuple[int, ...]) -> Fraction:
    """Exact minimum slack across all (i, g in Xi, j != i). >= 0 iff EFX."""
    bundles = ([], [], [])
    for g, owner in enumerate(a):
        bundles[owner].append(g)
    min_slack = None
    for i in range(3):
        Xi = bundles[i]
        if not Xi:
            continue
        sum_i = sum(C[i][g] for g in Xi)
        for j in range(3):
            if j == i:
                continue
            sum_j = sum(C[i][g] for g in bundles[j])
            for g in Xi:
                sl = sum_j - (sum_i - C[i][g])
                if min_slack is None or sl < min_slack:
                    min_slack = sl
    return min_slack if min_slack is not None else Fraction(0)


def model_to_fraction_matrix(model: z3.ModelRef, vars_matrix) -> list[list[Fraction]]:
    rows = []
    for row_vars in vars_matrix:
        row = []
        for v in row_vars:
            val = model.eval(v, model_completion=True)
            if isinstance(val, z3.RatNumRef):
                row.append(Fraction(val.numerator_as_long(), val.denominator_as_long()))
            elif isinstance(val, z3.IntNumRef):
                row.append(Fraction(val.as_long()))
            else:
                # Fallback via string
                row.append(Fraction(str(val)))
        rows.append(row)
    return rows


def z3_val_to_fraction(val) -> Fraction:
    # Careful: numerator_as_long fails if > 64 bits! Use as_fraction() or string parsing safely!
    if z3.is_rational_value(val):
        s = val.as_decimal(50) if False else str(val.as_fraction())
        return Fraction(s)
    return Fraction(str(val))


def model_to_fractions_safe(model: z3.ModelRef, vars_matrix) -> list[list[Fraction]]:
    rows = []
    for row_vars in vars_matrix:
        row = []
        for v in row_vars:
            val = model.eval(v, model_completion=True)
            if isinstance(val, z3.RatNumRef):
                row.append(val.as_fraction())
            elif isinstance(val, z3.IntNumRef):
                row.append(Fraction(val.as_long()))
            else:
                row.append(Fraction(str(val)))
        rows.append(row)
    return rows


def find_efx_for_matrix(
    C_frac: list[list[Fraction]], max_k: int = 32
) -> tuple[list[tuple[int, ...]], int, bool]:
    """
    Find exact EFX allocations for C_frac using fast C++ screening + exact Fraction verification.
    Returns (verified_allocs, total_verified_or_est_count, exact_exhaustive_used).
    """
    m = len(C_frac[0])

    # First try exact int64 scaling per row if scaled numbers fit safely in int64 (< 10^15)
    scaled_rows = []
    fits_int64 = True
    for i in range(3):
        lcm_den = 1
        for x in C_frac[i]:
            lcm_den = math.lcm(lcm_den, x.denominator)
        srow = [int(x * lcm_den) for x in C_frac[i]]
        if any(abs(v) > 10**15 for v in srow):
            fits_int64 = False
            break
        scaled_rows.append(srow)

    # Always run C++ double screening with ranking by slack so we pick ROBUST (high-slack) EFX allocs!
    # Normalize rows to sum 1 (if positive sum) so slack scales are comparable across rows!
    C_norm = []
    for i in range(3):
        rs = sum(C_frac[i])
        if rs > 0:
            C_norm.append([float(x / rs) for x in C_frac[i]])
        else:
            C_norm.append([0.0] * m)

    flat = (ctypes.c_double * (3 * m))(*[C_norm[i][g] for i in range(3) for g in range(m)])
    # Ask for up to 512 top candidates from double screen
    buf_cap = max(512, max_k * 4)
    out_codes = (ctypes.c_int * buf_cap)()
    out_slacks = (ctypes.c_double * buf_cap)()
    num_efx = ctypes.c_int(0)

    k_ret = _get_lib().find_efx_allocations(
        m, flat, ctypes.c_double(1e-9), buf_cap, out_codes, out_slacks, ctypes.byref(num_efx)
    )

    verified = []
    if num_efx.value > 0:
        for idx in range(k_ret):
            a = decode_alloc(out_codes[idx], m)
            if is_efx_exact(C_frac, a):
                verified.append(a)
                if len(verified) >= max_k:
                    break
        if verified:
            return verified, num_efx.value, False

    # Fallback 1: exact int64 C++ scan (guaranteed exact, zero float issue)
    if fits_int64:
        flat64 = (ctypes.c_int64 * (3 * m))(*[scaled_rows[i][g] for i in range(3) for g in range(m)])
        out_codes2 = (ctypes.c_int * max_k)()
        num_efx2 = ctypes.c_int(0)
        k_ret2 = _get_lib().find_exact_efx_int64(
            m, flat64, max_k, out_codes2, ctypes.byref(num_efx2)
        )
        if num_efx2.value > 0:
            verified = [decode_alloc(out_codes2[idx], m) for idx in range(k_ret2)]
            for a in verified:
                assert is_efx_exact(C_frac, a)
            return verified, num_efx2.value, True
        return [], 0, True

    # Fallback 2: pure Python exact Fraction exhaustive scan
    pow3 = 3**m
    for code in range(pow3):
        a = decode_alloc(code, m)
        if is_efx_exact(C_frac, a):
            verified.append(a)
            if len(verified) >= max_k:
                # Keep going only if we want exact count; returning early is fine if >0
                return verified, len(verified), False
    return verified, len(verified), True


# ---- Clause / Formula Encodings ----

def z3_sum_clean(terms):
    if not terms:
        return z3.RealVal(0)
    if len(terms) == 1:
        return terms[0]
    return z3.Sum(terms)


def bad_clause_z3(C, a: tuple[int, ...], include_self: bool = False):
    """
    Bad_a(C) = OR_{i, g in X_i(a), j != i} ( sum_{h in X_i} c_{ih} - c_{ig} > sum_{h in X_j} c_{ih} )
    Wait: for include_self=True, also includes j == i (used for independent second encoding).
    """
    m = len(a)
    bundles = ([], [], [])
    for g, owner in enumerate(a):
        bundles[owner].append(g)

    lits = []
    for i in range(3):
        Xi = bundles[i]
        if not Xi:
            continue
        sum_i = z3_sum_clean([C[i][g] for g in Xi])
        for j in range(3):
            if not include_self and j == i:
                continue
            Xj = bundles[j]
            sum_j = z3_sum_clean([C[i][h] for h in Xj])
            for g in Xi:
                lits.append(sum_i - C[i][g] > sum_j)
    return z3.Or(lits) if lits else z3.BoolVal(False)


def bad_clause_pruned(C, a: tuple[int, ...], disjoint_argmins: bool = True, encoding: str = "zhang"):
    r"""
    Logically equivalent Bad_a(C) under canonical constraints (nonnegativity + c_ii <= c_ig + col sort):
    - Bundles of size <= 1 cannot cause EFX envy (cost 0 <= nonnegative sum_j).
    - If disjoint_argmins and i in X_i(a), c_ii <= c_ig for all g in X_i, so g = i dominates all others in X_i.
    - For agent 0, columns 3..m-1 are monotonically ordered in row 0, so only the first (zhang) or last (alt)
      chore of X_0 \cap {3..m-1} needs to be considered alongside X_0 \cap {0,1,2}.
    """
    bundles = ([], [], [])
    for g, owner in enumerate(a):
        bundles[owner].append(g)

    lits = []
    for i in range(3):
        Xi = bundles[i]
        if len(Xi) <= 1:
            continue
        if disjoint_argmins and i in Xi:
            cand_g = [i]
        elif i == 0:
            rem = [g for g in Xi if g >= 3]
            cand_g = [g for g in Xi if g < 3]
            if rem:
                cand_g.append(min(rem) if encoding == "zhang" else max(rem))
        else:
            cand_g = Xi

        for g in cand_g:
            lhs = z3_sum_clean([C[i][h] for h in Xi if h != g])
            for j in range(3):
                if j == i:
                    continue
                Xj = bundles[j]
                rhs = z3_sum_clean([C[i][h] for h in Xj])
                lits.append(lhs > rhs)
    return z3.Or(lits) if lits else z3.BoolVal(False)


def lex_le_col(colA, colB):
    """colA <=_lex colB for length-3 vectors."""
    return z3.Or(
        colA[0] < colB[0],
        z3.And(colA[0] == colB[0], colA[1] < colB[1]),
        z3.And(colA[0] == colB[0], colA[1] == colB[1], colA[2] < colB[2]),
        z3.And(colA[0] == colB[0], colA[1] == colB[1], colA[2] == colB[2]),
    )


def lex_le_col_clean(colA, colB):
    return z3.Or(
        colA[0] < colB[0],
        z3.And(colA[0] == colB[0], colA[1] < colB[1]),
        z3.And(colA[0] == colB[0], colA[1] == colB[1], colA[2] <= colB[2]),
    )


def lex_ge_col_clean(colA, colB):
    return lex_le_col_clean(colB, colA)


def build_canonical_constraints(
    m: int,
    disjoint_argmins: bool = False,
    encoding: str = "zhang",
    agent_diag_sort: bool = False,
):
    """
    Build (C, constraints_list) where C is 3 x m array of Z3 Real variables.
    encoding == "zhang": unit row sums, lex increasing columns (0..m-1 or 3..m-1),
                         Zhang's exact disjointness disjunctions.
    encoding == "alt": positive row sums (>= 1 or > 0, let's use Sum == 1 or Sum > 0),
                       lex decreasing columns, simplified disjointness (c_pp < c_pg),
                       and optional agent_diag_sort (c_00 <= c_11 <= c_22).
    """
    C = [[z3.Real(f"c_{i}_{g}") for g in range(m)] for i in range(3)]
    cons = []

    # Nonnegativity
    for i in range(3):
        for g in range(m):
            cons.append(C[i][g] >= 0)

    # Row normalization
    if encoding == "zhang":
        for i in range(3):
            cons.append(z3.Sum(C[i]) == 1)
    elif encoding == "alt":
        # Positive row sums (Zhang alt uses > 0; we can use Sum >= 1 or Sum > 0)
        for i in range(3):
            cons.append(z3.Sum(C[i]) > 0)
    else:
        raise ValueError(f"Unknown encoding: {encoding}")

    if not disjoint_argmins:
        for g in range(m - 1):
            colA = [C[0][g], C[1][g], C[2][g]]
            colB = [C[0][g + 1], C[1][g + 1], C[2][g + 1]]
            if encoding == "zhang":
                cons.append(lex_le_col_clean(colA, colB))
            else:
                cons.append(lex_ge_col_clean(colA, colB))
    else:
        # c_{ii} <= c_{ig} for all i in {0,1,2}, g in M
        for i in range(3):
            for g in range(m):
                if g != i:
                    cons.append(C[i][i] <= C[i][g])

        # Disjointness L_p \cap L_q = empty
        if encoding == "zhang":
            for p in range(3):
                for q in range(p + 1, 3):
                    for g in range(m):
                        disj_p = [C[p][h] < C[p][g] for h in range(m) if h != g]
                        disj_q = [C[q][h] < C[q][g] for h in range(m) if h != g]
                        cons.append(z3.Or(disj_p + disj_q))
        else:
            # Simplified equivalent disjointness given c_{ii} <= c_{ig}
            for p in range(3):
                for q in range(p + 1, 3):
                    for g in range(m):
                        if g == p:
                            cons.append(C[q][q] < C[q][p])
                        elif g == q:
                            cons.append(C[p][p] < C[p][q])
                        else:
                            cons.append(z3.Or(C[p][p] < C[p][g], C[q][q] < C[q][g]))

        if agent_diag_sort:
            cons.append(C[0][0] <= C[1][1])
            cons.append(C[1][1] <= C[2][2])

        # Sort remaining columns 3..m-1
        for g in range(3, m - 1):
            colA = [C[0][g], C[1][g], C[2][g]]
            colB = [C[0][g + 1], C[1][g + 1], C[2][g + 1]]
            if encoding == "zhang":
                cons.append(lex_le_col_clean(colA, colB))
            else:
                cons.append(lex_ge_col_clean(colA, colB))

    return C, cons
