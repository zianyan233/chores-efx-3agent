import EFX.Defs
import EFX.Reductions

/-!
# Soundness of Pruning, Binary Split Trees, Dual Encodings, and Farkas Certificates

Proves (with zero Mathlib and zero `sorry`):
1. `badUnpruned_iff_badPruned`: Under `CanonicalAlt m c` (`m ≥ 3`), the unpruned EFX failure
   predicate `¬ IsEFX c a` is logically equivalent to the pruned clause `BadPrunedAlt hm c a`
   used in the SMT solver (`efx_common.bad_clause_pruned` with `disjoint_argmins=True`, `encoding="alt"`).
2. `tree_sound`: Soundness of finite binary split trees (`SplitTree m`) whose leaves are
   jointly refuted on `CanonicalAlt m` + path conditions + core `BadPrunedAlt` clauses.
3. `zhang16_implies_alt_rev`: Equivalence of Zhang's 16-variable normalization (`CanonicalZhang16`)
   under reversal of columns `3..m-1` (`revCols`) with `CanonicalAlt`.
4. `farkas_unsat_sound`: Certified linear-programming (Farkas) refutation soundness over
   rational homogeneous/affine constraints, with a kernel-decidable (`by decide`) self-test.
-/

namespace EFX

-- ============================================================================
-- 1. Pruned vs. Unpruned Bad-Clause Equivalence (`CanonicalAlt`)
-- ============================================================================

def hasTwoInBundle {m : Nat} (a : Fin m → Fin 3) (i : Fin 3) : Prop :=
  ∃ g1 g2 : Fin m, g1 ≠ g2 ∧ a g1 = i ∧ a g2 = i

def IsMaxTailChore (m : Nat) (a : Fin m → Fin 3) (g : Fin m) : Prop :=
  3 ≤ g.val ∧ a g = 0 ∧ ∀ h : Fin m, 3 ≤ h.val → a h = 0 → h.val ≤ g.val

def CandGAlt {m : Nat} (hm : 3 ≤ m) (a : Fin m → Fin 3) (i : Fin 3) (g : Fin m) : Prop :=
  if a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ = i then
    g.val = i.val
  else if i = 0 then
    g.val < 3 ∨ IsMaxTailChore m a g
  else
    True

def BadPrunedAlt {m : Nat} (hm : 3 ≤ m) (c : Fin 3 → Fin m → Rat) (a : Fin m → Fin 3) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ hasTwoInBundle a i ∧
    ∃ g : Fin m, a g = i ∧ CandGAlt hm a i g ∧ bundleCostFor c i j a < bundleCostWithout c i a g

theorem lexGeCol_c0_le {m : Nat} {c : Fin 3 → Fin m → Rat}
    (hlex : ∀ k : Nat, (hk1 : 3 ≤ k) → (hk2 : k + 1 < m) →
      LexGeCol c ⟨k, Nat.lt_of_succ_lt hk2⟩ ⟨k + 1, hk2⟩) :
    ∀ k1 k2 : Nat, (hk1 : 3 ≤ k1) → (hk12 : k1 ≤ k2) → (hk2 : k2 < m) →
      c 0 ⟨k2, hk2⟩ ≤ c 0 ⟨k1, Nat.lt_of_le_of_lt hk12 hk2⟩ := by
  intro k1 k2 hk1 hk12 hk2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk12
  subst hd
  induction d with
  | zero => exact Rat.le_refl
  | succ d ih =>
    have hlt1 : k1 + d < m := by omega
    have hlt2 : 3 ≤ k1 + d := by omega
    have hstep := hlex (k1 + d) hlt2 hk2
    have hc_step : c 0 ⟨(k1 + d) + 1, hk2⟩ ≤ c 0 ⟨k1 + d, hlt1⟩ := by
      rcases hstep with h0 | ⟨e0, _⟩ | ⟨e0, _⟩
      · exact Rat.le_of_lt h0
      · rw [e0]; exact Rat.le_refl
      · rw [e0]; exact Rat.le_refl
    exact Rat.le_trans hc_step (ih (by omega) hlt1)

theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := (Rat.add_le_add_left (c := -a)).mpr h
  rw [Rat.add_comm (-a) a, Rat.add_neg_cancel] at h1
  have h2 := (Rat.add_le_add_right (c := -b)).mpr h1
  rwa [Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2

theorem bundleCostWithout_mono_chore {m : Nat} (c : Fin 3 → Fin m → Rat)
    (a : Fin m → Fin 3) (i : Fin 3) {g1 g2 : Fin m}
    (hg1 : a g1 = i) (hg2 : a g2 = i) (hcle : c i g2 ≤ c i g1) :
    bundleCostWithout c i a g1 ≤ bundleCostWithout c i a g2 := by
  rw [bundleCostWithout_eq_sub c i a hg1, bundleCostWithout_eq_sub c i a hg2]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  apply (Rat.add_le_add_left (c := bundleCost c i a)).mpr
  exact rat_neg_le_neg hcle

theorem max_tail_chore_exists {m : Nat} (a : Fin m → Fin 3) (g : Fin m)
    (hg3 : 3 ≤ g.val) (hga : a g = 0) :
    ∃ gMax : Fin m, IsMaxTailChore m a gMax ∧ g.val ≤ gMax.val := by
  let S := List.finRange m
  have hex : ∃ x : Fin m, x ∈ S ∧ (3 ≤ x.val ∧ a x = 0) := ⟨g, List.mem_finRange g, hg3, hga⟩
  have hmax : ∀ l : List (Fin m), (∃ x, x ∈ l ∧ (3 ≤ x.val ∧ a x = 0)) →
      ∃ gm : Fin m, gm ∈ l ∧ (3 ≤ gm.val ∧ a gm = 0) ∧
        ∀ h, h ∈ l → (3 ≤ h.val ∧ a h = 0) → h.val ≤ gm.val := by
    intro l
    induction l with
    | nil => rintro ⟨x, hx, _⟩; exact False.elim (List.not_mem_nil hx)
    | cons x xs ih =>
      intro hne
      by_cases hxs : ∃ y, y ∈ xs ∧ (3 ≤ y.val ∧ a y = 0)
      · rcases ih hxs with ⟨gm, hgm_mem, hgm_p, hgm_max⟩
        by_cases hx_p : 3 ≤ x.val ∧ a x = 0
        · by_cases hlex : gm.val ≤ x.val
          · refine ⟨x, List.mem_cons_self, hx_p, ?_⟩
            intro h hh hh_p
            rcases List.mem_cons.mp hh with rfl | h_xs
            · exact Nat.le_refl _
            · exact Nat.le_trans (hgm_max h h_xs hh_p) hlex
          · refine ⟨gm, List.mem_cons_of_mem x hgm_mem, hgm_p, ?_⟩
            intro h hh hh_p
            rcases List.mem_cons.mp hh with rfl | h_xs
            · omega
            · exact hgm_max h h_xs hh_p
        · refine ⟨gm, List.mem_cons_of_mem x hgm_mem, hgm_p, ?_⟩
          intro h hh hh_p
          rcases List.mem_cons.mp hh with rfl | h_xs
          · exact absurd hh_p hx_p
          · exact hgm_max h h_xs hh_p
      · rcases hne with ⟨y, hy, hy_p⟩
        rcases List.mem_cons.mp hy with rfl | h_xs
        · refine ⟨y, List.mem_cons_self, hy_p, ?_⟩
          intro h hh hh_p
          rcases List.mem_cons.mp hh with rfl | h_xs2
          · exact Nat.le_refl _
          · exact absurd ⟨h, h_xs2, hh_p⟩ hxs
        · exact absurd ⟨y, h_xs, hy_p⟩ hxs
  rcases hmax S hex with ⟨gm, _, ⟨hgm3, hgma⟩, hgm_max⟩
  refine ⟨gm, ⟨hgm3, hgma, fun h hh3 hha => hgm_max h (List.mem_finRange h) ⟨hh3, hha⟩⟩, ?_⟩
  exact hgm_max g (List.mem_finRange g) ⟨hg3, hga⟩

/-- Equivalence of `¬ IsEFX c a` and `BadPrunedAlt` under `CanonicalAlt m c` (`m ≥ 3`). -/
theorem badUnpruned_iff_badPruned {m : Nat} (hm : 3 ≤ m) {c : Fin 3 → Fin m → Rat}
    (hcan : CanonicalAlt m c) (a : Fin m → Fin 3) :
    ¬ IsEFX c a ↔ BadPrunedAlt hm c a := by
  constructor
  · intro h_not
    have hex_viol : ∃ i j : Fin 3, ∃ g : Fin m, a g = i ∧
        bundleCostFor c i j a < bundleCostWithout c i a g := by
      apply Classical.byContradiction
      intro hno
      apply h_not
      intro i j g hagi
      apply Rat.not_lt.mp
      intro hlt
      exact hno ⟨i, j, g, hagi, hlt⟩
    rcases hex_viol with ⟨i, j, g, hagi, hlt⟩
    have hij : i ≠ j := by
      intro heq
      subst heq
      rw [bundleCostWithout_eq_sub c i a hagi] at hlt
      have hle : bundleCost c i a - c i g ≤ bundleCost c i a :=
        rat_sub_le_self (hcan.nonneg i g)
      exact Rat.not_lt.mpr hle hlt
    have htwo : hasTwoInBundle a i := by
      apply Classical.byContradiction
      intro hno
      have h_all_eq : ∀ h : Fin m, a h = i → h = g := by
        intro h hahi
        apply Classical.byContradiction
        intro hne
        exact hno ⟨h, g, hne, hahi, hagi⟩
      have h0 : bundleCostWithout c i a g = 0 := by
        unfold bundleCostWithout
        have hcon : (ratSum m fun g_1 => if a g_1 == i && g_1 != g then c i g_1 else 0) =
            ratSum m (fun _ => 0) := by
          apply ratSum_congr
          intro h
          by_cases hah : a h = i
          · have heq := h_all_eq h hah
            simp [heq]
          · have hneB : (a h == i) = false := Bool.eq_false_iff.mpr (fun hb => hah (beq_iff_eq.mp hb))
            simp [hneB]
        rw [hcon, ratSum_zero_fn]
      rw [h0] at hlt
      have hnonneg : 0 ≤ bundleCostFor c i j a := bundleCostFor_nonneg hcan.nonneg i j a
      exact Rat.not_lt.mpr hnonneg hlt
    -- Pick the canonical candidate chore `g'` dominating `g`.
    have hi_lt : i.val < m := Nat.lt_of_lt_of_le i.isLt hm
    let gDiag : Fin m := ⟨i.val, hi_lt⟩
    by_cases hdiag : a gDiag = i
    · have hlt' : bundleCostFor c i j a < bundleCostWithout c i a gDiag := by
        refine rat_lt_of_lt_of_le hlt ?_
        exact bundleCostWithout_mono_chore c a i hagi hdiag (hcan.diag_min i hi_lt g)
      refine ⟨i, j, hij, htwo, gDiag, hdiag, ?_, hlt'⟩
      unfold CandGAlt
      have hdiag' : a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ = i := hdiag
      simp [hdiag']; rfl
    · by_cases hi0 : i = 0
      · subst hi0
        have hdiag' : ¬ a ⟨0, Nat.lt_of_lt_of_le (0 : Fin 3).isLt hm⟩ = 0 := hdiag
        by_cases hg3 : g.val < 3
        · refine ⟨0, j, hij, htwo, g, hagi, ?_, hlt⟩
          unfold CandGAlt
          split
          · rename_i h'; exact absurd h' hdiag'
          · simp [hg3]
        · have hge3 : 3 ≤ g.val := Nat.le_of_not_lt hg3
          rcases max_tail_chore_exists a g hge3 hagi with ⟨gMax, hgMax, hgle⟩
          have hcle : c 0 gMax ≤ c 0 g :=
            lexGeCol_c0_le hcan.lex_tail g.val gMax.val hge3 hgle gMax.isLt
          have hlt' : bundleCostFor c 0 j a < bundleCostWithout c 0 a gMax := by
            refine rat_lt_of_lt_of_le hlt ?_
            exact bundleCostWithout_mono_chore c a 0 hagi hgMax.2.1 hcle
          refine ⟨0, j, hij, htwo, gMax, hgMax.2.1, ?_, hlt'⟩
          unfold CandGAlt
          split
          · rename_i h'; exact absurd h' hdiag'
          · simp [hgMax]
      · refine ⟨i, j, hij, htwo, g, hagi, ?_, hlt⟩
        unfold CandGAlt
        have hdiag' : ¬ a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ = i := hdiag
        simp [hdiag', hi0]
  · rintro ⟨i, j, _, _, g, hagi, _, hlt⟩ hefx
    exact Rat.not_lt.mpr (hefx i j g hagi) hlt

-- ============================================================================
-- 2. Binary Split-Tree Soundness
-- ============================================================================

inductive SplitTree (m : Nat) : Type
  | leaf (core : List (Fin m → Fin 3))
  | branch (cond : (Fin 3 → Fin m → Rat) → Prop) (left right : SplitTree m)

def TreeLeavesUnsat (m : Nat) (hm : 3 ≤ m) :
    SplitTree m → ((Fin 3 → Fin m → Rat) → Prop) → Prop
  | .leaf core, pathCond =>
      ∀ c : Fin 3 → Fin m → Rat, CanonicalAlt m c → pathCond c →
        (∀ a ∈ core, BadPrunedAlt hm c a) → False
  | .branch cond left right, pathCond =>
      TreeLeavesUnsat m hm left (fun c => pathCond c ∧ cond c) ∧
      TreeLeavesUnsat m hm right (fun c => pathCond c ∧ ¬ cond c)

theorem tree_sound_aux {m : Nat} (hm : 3 ≤ m) (t : SplitTree m)
    {pathCond : (Fin 3 → Fin m → Rat) → Prop}
    (ht : TreeLeavesUnsat m hm t pathCond)
    {c : Fin 3 → Fin m → Rat} (hcan : CanonicalAlt m c) (hp : pathCond c)
    (h_no : ∀ a : Fin m → Fin 3, ¬ IsEFX c a) : False := by
  induction t generalizing pathCond with
  | leaf core =>
    exact ht c hcan hp (fun a _ => (badUnpruned_iff_badPruned hm hcan a).mp (h_no a))
  | branch cond left right ihL ihR =>
    by_cases hc : cond c
    · exact ihL ht.1 ⟨hp, hc⟩
    · exact ihR ht.2 ⟨hp, hc⟩

theorem tree_sound {m : Nat} (hm : 3 ≤ m) (t : SplitTree m)
    (ht : TreeLeavesUnsat m hm t (fun _ => True)) :
    ∀ c : Fin 3 → Fin m → Rat, CanonicalAlt m c → ∃ a : Fin m → Fin 3, IsEFX c a := by
  intro c hcan
  apply Classical.byContradiction
  intro hno
  have h_no : ∀ a, ¬ IsEFX c a := fun a ha => hno ⟨a, ha⟩
  exact tree_sound_aux hm t ht hcan trivial h_no

-- ============================================================================
-- 3. Dual-Encoding Equivalence (`CanonicalZhang16` under Column Reversal)
-- ============================================================================

structure CanonicalZhang16 (m : Nat) (c : Fin 3 → Fin m → Rat) : Prop where
  nonneg : NonnegInstance m c
  sum_eq_one : ∀ i : Fin 3, ratSum m (c i) = 1
  diag_min : ∀ i : Fin 3, ∀ hi : i.val < m, ∀ g : Fin m, c i ⟨i.val, hi⟩ ≤ c i g
  disjoint_exact : ∀ p q : Fin 3, p ≠ q → ∀ g : Fin m,
    (∃ h : Fin m, h ≠ g ∧ c p h < c p g) ∨ (∃ h : Fin m, h ≠ g ∧ c q h < c q g)
  diag_sort : (h0 : 0 < m) → (h1 : 1 < m) → (h2 : 2 < m) →
    c 0 ⟨0, h0⟩ ≤ c 1 ⟨1, h1⟩ ∧ c 1 ⟨1, h1⟩ ≤ c 2 ⟨2, h2⟩
  lex_tail : ∀ k : Nat, (hk1 : 3 ≤ k) → (hk2 : k + 1 < m) →
    LexLeCol c ⟨k, Nat.lt_of_succ_lt hk2⟩ ⟨k + 1, hk2⟩

def revIdx (m : Nat) (g : Fin m) : Fin m :=
  if h : g.val < 3 then g else ⟨(m + 2) - g.val, by omega⟩

theorem revIdx_inv (m : Nat) (_hm : 3 ≤ m) (g : Fin m) : revIdx m (revIdx m g) = g := by
  unfold revIdx
  by_cases hg : g.val < 3
  · simp [hg]
  · have hr : ¬ ((m + 2) - g.val < 3) := by omega
    apply Fin.ext
    simp [hg, hr]
    omega

def revCols {m : Nat} (c : Fin 3 → Fin m → Rat) : Fin 3 → Fin m → Rat :=
  fun i g => c i (revIdx m g)

theorem lexLeCol_trans_step {m : Nat} {c : Fin 3 → Fin m → Rat}
    (hlex : ∀ k : Nat, (hk1 : 3 ≤ k) → (hk2 : k + 1 < m) →
      LexLeCol c ⟨k, Nat.lt_of_succ_lt hk2⟩ ⟨k + 1, hk2⟩)
    {k : Nat} (hk1 : 3 ≤ k) (hk2 : k + 1 < m) :
    LexLeCol c ⟨k, Nat.lt_of_succ_lt hk2⟩ ⟨k + 1, hk2⟩ :=
  hlex k hk1 hk2

theorem zhang16_implies_alt_rev {m : Nat} (hm : 3 ≤ m) {c : Fin 3 → Fin m → Rat}
    (hz : CanonicalZhang16 m c) : CanonicalAlt m (revCols c) := by
  have hrev_diag : ∀ (i : Fin 3) (hi : i.val < m), revIdx m ⟨i.val, hi⟩ = ⟨i.val, hi⟩ := by
    intro i hi
    unfold revIdx
    have hlt : i.val < 3 := i.isLt
    simp [hlt]
  refine
    { nonneg := fun i g => hz.nonneg i (revIdx m g)
      pos_sum := by
        intro i
        have hsum : ratSum m (revCols c i) = 1 := by
          change ratSum m (fun g => c i (revIdx m g)) = 1
          rw [ratSum_perm (c i) (revIdx m) (revIdx m) (revIdx_inv m hm) (revIdx_inv m hm)]
          exact hz.sum_eq_one i
        rw [hsum]; decide
      sum_eq_one := by
        intro i
        change ratSum m (fun g => c i (revIdx m g)) = 1
        rw [ratSum_perm (c i) (revIdx m) (revIdx m) (revIdx_inv m hm) (revIdx_inv m hm)]
        exact hz.sum_eq_one i
      diag_min := by
        intro i hi g
        dsimp [revCols]
        rw [hrev_diag i hi]
        exact hz.diag_min i hi (revIdx m g)
      disjoint := by
        intro p q hpq g hp hq
        dsimp [revCols]
        rw [hrev_diag p hp, hrev_diag q hq]
        rcases hz.disjoint_exact p q hpq (revIdx m g) with ⟨h, _, hlt⟩ | ⟨h, _, hlt⟩
        · exact Or.inl (rat_lt_of_le_of_lt (hz.diag_min p hp h) hlt)
        · exact Or.inr (rat_lt_of_le_of_lt (hz.diag_min q hq h) hlt)
      diag_sort := by
        intro h0 h1 h2
        dsimp [revCols]
        have h0' : revIdx m ⟨0, h0⟩ = ⟨0, h0⟩ := by unfold revIdx; simp
        have h1' : revIdx m ⟨1, h1⟩ = ⟨1, h1⟩ := by unfold revIdx; simp
        have h2' : revIdx m ⟨2, h2⟩ = ⟨2, h2⟩ := by unfold revIdx; simp
        rw [h0', h1', h2']
        exact hz.diag_sort h0 h1 h2
      lex_tail := by
        intro k hk1 hk2
        unfold LexGeCol LexLeCol revCols
        have hA : ¬ k < 3 := by omega
        have hB : ¬ (k + 1) < 3 := by omega
        have hrA : revIdx m ⟨k, Nat.lt_of_succ_lt hk2⟩ = ⟨(m + 2) - k, by omega⟩ := by
          unfold revIdx; simp [hA]
        have hrB : revIdx m ⟨k + 1, hk2⟩ = ⟨(m + 2) - (k + 1), by omega⟩ := by
          unfold revIdx; simp [hB]
        have heq_idx : (⟨(m + 2) - k, by omega⟩ : Fin m) = ⟨((m + 2) - (k + 1)) + 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hrB, hrA, heq_idx]
        exact hz.lex_tail ((m + 2) - (k + 1)) (by omega) (by omega) }

-- ============================================================================
-- 4. Certified Rational Farkas / LP Refutation Checker
-- ============================================================================

structure LinIneq (m : Nat) where
  coeff : Fin 3 → Fin m → Rat
  rhs : Rat
  strict : Bool

def dotProd {m : Nat} (a c : Fin 3 → Fin m → Rat) : Rat :=
  ratSum 3 (fun i => ratSum m (fun g => a i g * c i g))

def evalLinIneq {m : Nat} (e : LinIneq m) (c : Fin 3 → Fin m → Rat) : Rat :=
  dotProd e.coeff c + e.rhs

def holdsLinIneq {m : Nat} (e : LinIneq m) (c : Fin 3 → Fin m → Rat) : Prop :=
  if e.strict then 0 < evalLinIneq e c else 0 ≤ evalLinIneq e c

theorem dotProd_zero_left {m : Nat} (c : Fin 3 → Fin m → Rat) :
    dotProd (fun _ _ => 0) c = 0 := by
  unfold dotProd
  have hrow : ∀ i : Fin 3, ratSum m (fun g => (0 : Rat) * c i g) = 0 := by
    intro i
    have hcon : ratSum m (fun g => (0 : Rat) * c i g) = ratSum m (fun _ => 0) :=
      ratSum_congr (fun g => Rat.zero_mul _)
    rw [hcon, ratSum_zero_fn]
  have houter : ratSum 3 (fun i => ratSum m (fun g => (0 : Rat) * c i g)) = ratSum 3 (fun _ => 0) :=
    ratSum_congr hrow
  rw [houter, ratSum_zero_fn]

theorem dotProd_add_left {m : Nat} (a b c : Fin 3 → Fin m → Rat) :
    dotProd (fun i g => a i g + b i g) c = dotProd a c + dotProd b c := by
  unfold dotProd
  have hrow : ∀ i : Fin 3, ratSum m (fun g => (a i g + b i g) * c i g) =
      ratSum m (fun g => a i g * c i g) + ratSum m (fun g => b i g * c i g) := by
    intro i
    rw [← ratSum_add]
    apply ratSum_congr
    intro g
    exact Rat.add_mul (a i g) (b i g) (c i g)
  rw [← ratSum_add]
  exact ratSum_congr hrow

theorem dotProd_scale_left {m : Nat} (s : Rat) (a c : Fin 3 → Fin m → Rat) :
    dotProd (fun i g => s * a i g) c = s * dotProd a c := by
  unfold dotProd
  have hrow : ∀ i : Fin 3, ratSum m (fun g => (s * a i g) * c i g) =
      s * ratSum m (fun g => a i g * c i g) := by
    intro i
    rw [← ratSum_scale_left]
    apply ratSum_congr
    intro g
    exact Rat.mul_assoc s (a i g) (c i g)
  rw [ratSum_congr hrow, ← ratSum_scale_left]

def sumCoeff {m : Nat} : List (LinIneq m × Rat) → Fin 3 → Fin m → Rat
  | [] => fun _ _ => 0
  | (e, lam) :: rest => fun i g => lam * e.coeff i g + sumCoeff rest i g

def sumRhs {m : Nat} : List (LinIneq m × Rat) → Rat
  | [] => 0
  | (e, lam) :: rest => lam * e.rhs + sumRhs rest

def hasStrictPos {m : Nat} : List (LinIneq m × Rat) → Bool
  | [] => false
  | (e, lam) :: rest => (e.strict && decide (0 < lam)) || hasStrictPos rest

def nonnegLams {m : Nat} : List (LinIneq m × Rat) → Bool
  | [] => true
  | (_, lam) :: rest => decide (0 ≤ lam) && nonnegLams rest

def allCoeffZero {m : Nat} (a : Fin 3 → Fin m → Rat) : Bool :=
  (List.finRange 3).all fun i =>
    (List.finRange m).all fun g => decide (a i g = 0)

def checkFarkasCert {m : Nat} (pairs : List (LinIneq m × Rat)) : Bool :=
  nonnegLams pairs &&
  allCoeffZero (sumCoeff pairs) &&
  (decide (sumRhs pairs < 0) || (decide (sumRhs pairs ≤ 0) && hasStrictPos pairs))

theorem rat_add4 (a b c d : Rat) : (a + c) + (b + d) = (a + b) + (c + d) := by
  rw [Rat.add_assoc a c (b + d), ← Rat.add_assoc c b d, Rat.add_comm c b, Rat.add_assoc b c d, ← Rat.add_assoc a b (c + d)]

theorem eval_comb_nonneg {m : Nat} (pairs : List (LinIneq m × Rat))
    (c : Fin 3 → Fin m → Rat)
    (hn : nonnegLams pairs = true)
    (hh : ∀ p ∈ pairs, holdsLinIneq p.1 c) :
    (if hasStrictPos pairs then
      0 < dotProd (sumCoeff pairs) c + sumRhs pairs
    else
      0 ≤ dotProd (sumCoeff pairs) c + sumRhs pairs) := by
  induction pairs with
  | nil =>
    dsimp [hasStrictPos, sumCoeff, sumRhs]
    rw [dotProd_zero_left, Rat.zero_add]
    exact Rat.le_refl
  | cons p rest ih =>
    rcases p with ⟨e, lam⟩
    dsimp [nonnegLams] at hn
    rw [Bool.and_eq_true] at hn
    have hlam : 0 ≤ lam := decide_eq_true_eq.mp hn.1
    have ih_rest := ih hn.2 (fun q hq => hh q (List.mem_cons_of_mem (e, lam) hq))
    have he := hh (e, lam) List.mem_cons_self
    dsimp at he
    have heq_comb : dotProd (sumCoeff ((e, lam) :: rest)) c + sumRhs ((e, lam) :: rest) =
        lam * evalLinIneq e c + (dotProd (sumCoeff rest) c + sumRhs rest) := by
      dsimp [sumCoeff, sumRhs, evalLinIneq]
      rw [dotProd_add_left, dotProd_scale_left, Rat.mul_add]
      exact rat_add4 (lam * dotProd e.coeff c) (lam * e.rhs) (dotProd (sumCoeff rest) c) (sumRhs rest)
    rw [heq_comb]
    dsimp [hasStrictPos]
    by_cases hs : e.strict = true ∧ 0 < lam
    · have hbs : (e.strict && decide (0 < lam)) = true := by
        simp [hs.1, hs.2]
      have hpos_term : 0 < lam * evalLinIneq e c := by
        unfold holdsLinIneq at he
        simp [hs.1] at he
        have := rat_mul_lt_mul_of_pos_right he hs.2
        rw [Rat.zero_mul, Rat.mul_comm] at this
        exact this
      have hnonneg_rest : 0 ≤ dotProd (sumCoeff rest) c + sumRhs rest := by
        by_cases hr : hasStrictPos rest = true
        · simp only [hr, ↓reduceIte] at ih_rest; exact Rat.le_of_lt ih_rest
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at ih_rest; exact ih_rest
      simp only [hbs, Bool.true_or, ↓reduceIte]
      have h00 : (0 : Rat) + 0 = 0 := Rat.add_zero 0
      exact h00 ▸ rat_add_lt_of_lt_of_le hpos_term hnonneg_rest
    · have hbs : (e.strict && decide (0 < lam)) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        rw [Bool.and_eq_true] at ht
        exact hs ⟨ht.1, decide_eq_true_eq.mp ht.2⟩
      have hnonneg_term : 0 ≤ lam * evalLinIneq e c := by
        unfold holdsLinIneq at he
        have he_le : 0 ≤ evalLinIneq e c := by
          cases hst : e.strict
          · simp [hst] at he; exact he
          · simp [hst] at he; exact Rat.le_of_lt he
        have := rat_mul_le_mul_of_nonneg_right he_le hlam
        rw [Rat.zero_mul, Rat.mul_comm] at this
        exact this
      simp only [hbs, Bool.false_or]
      have h00 : (0 : Rat) + 0 = 0 := Rat.add_zero 0
      by_cases hr : hasStrictPos rest = true
      · simp only [hr, ↓reduceIte] at ih_rest ⊢
        exact h00 ▸ rat_add_lt_of_le_of_lt hnonneg_term ih_rest
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at ih_rest ⊢
        exact h00 ▸ rat_add_le_add hnonneg_term ih_rest

theorem farkas_unsat_sound {m : Nat} (pairs : List (LinIneq m × Rat))
    (hcert : checkFarkasCert pairs = true)
    (c : Fin 3 → Fin m → Rat) (hh : ∀ p ∈ pairs, holdsLinIneq p.1 c) : False := by
  unfold checkFarkasCert at hcert
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hn, hzero⟩, hrhs⟩
  have hcomb := eval_comb_nonneg pairs c hn hh
  have hcoeff0 : ∀ i : Fin 3, ∀ g : Fin m, sumCoeff pairs i g = 0 := by
    intro i g
    unfold allCoeffZero at hzero
    rw [List.all_eq_true] at hzero
    have hi := hzero i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    exact decide_eq_true_eq.mp (hi g (List.mem_finRange g))
  have heq_zero_fn : sumCoeff pairs = fun _ _ => 0 := by
    funext i g; exact hcoeff0 i g
  rw [heq_zero_fn, dotProd_zero_left, Rat.zero_add] at hcomb
  rw [Bool.or_eq_true] at hrhs
  rcases hrhs with hlt | hstrict
  · have hsum_lt : sumRhs pairs < 0 := decide_eq_true_eq.mp hlt
    by_cases hs : hasStrictPos pairs = true
    · simp only [hs, ↓reduceIte] at hcomb
      exact Rat.lt_irrefl (rat_lt_trans hcomb hsum_lt)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hcomb
      exact Rat.not_lt.mpr hcomb hsum_lt
  · rw [Bool.and_eq_true] at hstrict
    have hle0 : sumRhs pairs ≤ 0 := decide_eq_true_eq.mp hstrict.1
    have hs : hasStrictPos pairs = true := hstrict.2
    simp only [hs, ↓reduceIte] at hcomb
    exact Rat.not_lt.mpr hle0 hcomb

-- Kernel-verified sanity check of the rational Farkas certificate verifier:
-- `x ≥ 0` and `-x - 1 ≥ 0` (`λ_1 = 1, λ_2 = 1`) certifies `False`.
example : checkFarkasCert (m := 3)
    [ ({ coeff := fun i g => if i == 0 && g == 0 then 1 else 0, rhs := 0, strict := false }, 1),
      ({ coeff := fun i g => if i == 0 && g == 0 then -1 else 0, rhs := -1, strict := false }, 1) ] = true := by
  simp only [checkFarkasCert, nonnegLams, allCoeffZero, sumCoeff, sumRhs, hasStrictPos,
    Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    Rat.one_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add, and_true]
  refine ⟨⟨⟨Rat.le_refl, Rat.le_refl⟩, fun i _ g _ => ?_⟩, Or.inl (by decide)⟩
  rcases fin3_eq i with rfl | rfl | rfl <;>
  rcases fin3_eq g with rfl | rfl | rfl <;>
  simp [Rat.add_neg_cancel, Rat.add_zero]

end EFX
