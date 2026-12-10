import EFX.Defs

/-!
# Analytical Reductions for 3-Agent Additive Chores EFX

Proves (with zero Mathlib and zero `sorry`):
1. `efx_of_zero_row`: Zero-Row Lemma.
2. `efx_acyclic_envy`: Top-Trading Cycle Elimination on 3 agents (`n = 3`).
3. `efx_insertion_shared_cheapest`: Shared-Cheapest-Chore Insertion Lemma for `n = 3`.
4. `efx_of_canonical_alt`: Full symmetry-breaking reduction to `CanonicalAlt`.
-/

namespace EFX

-- ============================================================================
-- 0. Generic Minimum Over a Nonempty Filtered List
-- ============================================================================

theorem exists_min_over_list {α : Type} (l : List α) (P : α → Prop) (f : α → Rat)
    (hne : ∃ x, x ∈ l ∧ P x) :
    ∃ x, x ∈ l ∧ P x ∧ ∀ y, y ∈ l → P y → f x ≤ f y := by
  classical
  induction l with
  | nil =>
    rcases hne with ⟨x, hx, _⟩
    contradiction
  | cons a t ih =>
    by_cases ht : ∃ y, y ∈ t ∧ P y
    · rcases ih ht with ⟨m, hm_mem, hmP, hm_min⟩
      by_cases ha : P a
      · by_cases hle : f a ≤ f m
        · refine ⟨a, List.Mem.head t, ha, ?_⟩
          intro y hy hyP
          rcases List.mem_cons.mp hy with rfl | hy_t
          · exact Rat.le_refl
          · exact Rat.le_trans hle (hm_min y hy_t hyP)
        · refine ⟨m, List.Mem.tail a hm_mem, hmP, ?_⟩
          intro y hy hyP
          rcases List.mem_cons.mp hy with rfl | hy_t
          · exact Rat.le_of_lt (Rat.not_le.mp hle)
          · exact hm_min y hy_t hyP
      · refine ⟨m, List.Mem.tail a hm_mem, hmP, ?_⟩
        intro y hy hyP
        rcases List.mem_cons.mp hy with rfl | hy_t
        · exact absurd hyP ha
        · exact hm_min y hy_t hyP
    · rcases hne with ⟨x, hx, hxP⟩
      rcases List.mem_cons.mp hx with rfl | hx_t
      · refine ⟨x, List.Mem.head t, hxP, ?_⟩
        intro y hy hyP
        rcases List.mem_cons.mp hy with rfl | hy_t
        · exact Rat.le_refl
        · exact absurd ⟨y, hy_t, hyP⟩ ht
      · exact absurd ⟨x, hx_t, hxP⟩ ht

-- ============================================================================
-- 1. Zero-Row Lemma
-- ============================================================================

theorem efx_of_zero_row {m : Nat} {c : Fin 3 → Fin m → Rat} (hc : NonnegInstance m c)
    (i0 : Fin 3) (hzero : ∀ g : Fin m, c i0 g = 0) :
    IsEFX c (fun _ => i0) := by
  intro i j g hgi
  dsimp at hgi
  subst hgi
  have hL : bundleCostWithout c i0 (fun _ => i0) g = 0 := by
    unfold bundleCostWithout
    have heq : (fun x : Fin m => if ((fun _ : Fin m => i0) x == i0 && x != g) then c i0 x else 0) =
        fun _ => 0 := by
      funext x
      split <;> simp [hzero x]
    rw [heq, ratSum_zero_fn]
  rw [hL]
  exact bundleCostFor_nonneg hc i0 j (fun _ => i0)

-- ============================================================================
-- 2. Explicit 3-Agent Permutations & Top-Trading Cycle Elimination
-- ============================================================================

def perm3Fun : Fin 6 → Fin 3 → Fin 3
  | 0, x => x
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 2 | 5, 1 => 0 | 5, 2 => 1

def perm3Inv : Fin 6 → Fin 3 → Fin 3
  | 0 => perm3Fun 0
  | 1 => perm3Fun 1
  | 2 => perm3Fun 2
  | 3 => perm3Fun 3
  | 4 => perm3Fun 5
  | 5 => perm3Fun 4

theorem perm3_left_inv : ∀ k : Fin 6, ∀ x : Fin 3, perm3Inv k (perm3Fun k x) = x := by
  decide

theorem perm3_right_inv : ∀ k : Fin 6, ∀ y : Fin 3, perm3Fun k (perm3Inv k y) = y := by
  decide

def allFin6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

theorem mem_allFin6 (k : Fin 6) : k ∈ allFin6 := by
  rcases k with ⟨k, hk⟩
  match k with
  | 0 => simp [allFin6]
  | 1 => simp [allFin6]
  | 2 => simp [allFin6]
  | 3 => simp [allFin6]
  | 4 => simp [allFin6]
  | 5 => simp [allFin6]

def allFin3 : List (Fin 3) := [0, 1, 2]

theorem mem_allFin3 (i : Fin 3) : i ∈ allFin3 := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [allFin3]
  | 1 => simp [allFin3]
  | 2 => simp [allFin3]

/-- Permuting the 3 bundles among the 3 agents: agent `i` gets `π i`'s bundle under `a`. -/
def permuteBundles {m : Nat} (a : Fin m → Fin 3) (πInv : Fin 3 → Fin 3) : Fin m → Fin 3 :=
  fun g => πInv (a g)

theorem beq_perm_iff (π πInv : Fin 3 → Fin 3)
    (hL : ∀ x, πInv (π x) = x) (hR : ∀ y, π (πInv y) = y) (u v : Fin 3) :
    (πInv u == v) = (u == π v) := by
  cases h : u == π v with
  | true =>
    have h' := beq_iff_eq.mp h
    rw [h', hL]; simp
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have h1 := beq_iff_eq.mp ht
    have h2 := congrArg π h1
    rw [hR] at h2
    have h3 : (u == π v) = true := beq_iff_eq.mpr h2
    rw [h3] at h
    contradiction

theorem bundleCostFor_permuteBundles {m : Nat} (c : Fin 3 → Fin m → Rat)
    (a : Fin m → Fin 3) (π πInv : Fin 3 → Fin 3)
    (hL : ∀ x, πInv (π x) = x) (hR : ∀ y, π (πInv y) = y) (i j : Fin 3) :
    bundleCostFor c i j (permuteBundles a πInv) = bundleCostFor c i (π j) a := by
  unfold bundleCostFor permuteBundles
  apply ratSum_congr
  intro g
  simp [beq_perm_iff π πInv hL hR (a g) j]

theorem bundleCost_permuteBundles {m : Nat} (c : Fin 3 → Fin m → Rat)
    (a : Fin m → Fin 3) (π πInv : Fin 3 → Fin 3)
    (hL : ∀ x, πInv (π x) = x) (hR : ∀ y, π (πInv y) = y) (i : Fin 3) :
    bundleCost c i (permuteBundles a πInv) = bundleCostFor c i (π i) a :=
  bundleCostFor_permuteBundles c a π πInv hL hR i i

theorem efx_of_ef_row {m : Nat} {c : Fin 3 → Fin m → Rat} (hc : NonnegInstance m c)
    {b : Fin m → Fin 3} (i : Fin 3)
    (hef : ∀ j : Fin 3, bundleCost c i b ≤ bundleCostFor c i j b) :
    ∀ j : Fin 3, ∀ g : Fin m, b g = i → bundleCostWithout c i b g ≤ bundleCostFor c i j b := by
  intro j g hbg
  rw [bundleCostWithout_eq_sub c i b hbg]
  exact Rat.le_trans (rat_sub_le_self (hc i g)) (hef j)

theorem efx_of_swap_other_pair {m : Nat} {c : Fin 3 → Fin m → Rat}
    {b : Fin m → Fin 3} (hb : IsEFX c b)
    (π πInv : Fin 3 → Fin 3) (hL : ∀ x, πInv (π x) = x) (hR : ∀ y, π (πInv y) = y)
    (i : Fin 3) (hfix : π i = i) :
    ∀ j : Fin 3, ∀ g : Fin m,
      permuteBundles b πInv g = i →
      bundleCostWithout c i (permuteBundles b πInv) g ≤
        bundleCostFor c i j (permuteBundles b πInv) := by
  intro j g hpg
  have hbg : b g = i := by
    have := congrArg π hpg
    unfold permuteBundles at this
    rwa [hR, hfix] at this
  have hwithout : bundleCostWithout c i (permuteBundles b πInv) g = bundleCostWithout c i b g := by
    unfold bundleCostWithout permuteBundles
    apply ratSum_congr
    intro x
    have hb1 := beq_perm_iff π πInv hL hR (b x) i
    rw [hfix] at hb1
    simp [hb1]
  rw [hwithout, bundleCostFor_permuteBundles c b π πInv hL hR i j]
  exact hb i (π j) g hbg

def totalSocialCost {m : Nat} (c : Fin 3 → Fin m → Rat) (b : Fin m → Fin 3) : Rat :=
  bundleCost c 0 b + bundleCost c 1 b + bundleCost c 2 b

theorem fin3_eq (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨a, ha⟩
  match a with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

theorem fin3_third (x y z w : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwx : w ≠ x) (hwy : w ≠ y) : w = z := by
  rcases fin3_eq x with rfl | rfl | rfl <;>
  rcases fin3_eq y with rfl | rfl | rfl <;>
  rcases fin3_eq z with rfl | rfl | rfl <;>
  rcases fin3_eq w with rfl | rfl | rfl <;>
  simp_all

theorem perm3_comp_exists (k : Fin 6) (τ τInv : Fin 3 → Fin 3)
    (hL : ∀ x, τInv (τ x) = x) (hR : ∀ y, τ (τInv y) = y) :
    ∃ k' : Fin 6, (∀ x, perm3Fun k' x = perm3Fun k (τ x)) ∧
      (∀ y, perm3Inv k' y = τInv (perm3Inv k y)) := by
  let f : Fin 3 → Fin 3 := fun x => perm3Fun k (τ x)
  let fInv : Fin 3 → Fin 3 := fun y => τInv (perm3Inv k y)
  have hfL : ∀ x, fInv (f x) = x := fun x => by simp [f, fInv, perm3_left_inv, hL]
  have hfR : ∀ y, f (fInv y) = y := fun y => by simp [f, fInv, hR, perm3_right_inv]
  have h01 : f 0 ≠ f 1 := fun h => by have := congrArg fInv h; rw [hfL, hfL] at this; exact absurd this (by decide)
  have h02 : f 0 ≠ f 2 := fun h => by have := congrArg fInv h; rw [hfL, hfL] at this; exact absurd this (by decide)
  have h12 : f 1 ≠ f 2 := fun h => by have := congrArg fInv h; rw [hfL, hfL] at this; exact absurd this (by decide)
  have finish (k' : Fin 6) (hk0 : f 0 = perm3Fun k' 0) (hk1 : f 1 = perm3Fun k' 1)
      (hk2 : f 2 = perm3Fun k' 2) :
      ∃ k'' : Fin 6, (∀ x, perm3Fun k'' x = f x) ∧ (∀ y, perm3Inv k'' y = fInv y) := by
    have hfun : ∀ x, perm3Fun k' x = f x := by
      intro x
      rcases fin3_eq x with rfl | rfl | rfl
      · exact hk0.symm
      · exact hk1.symm
      · exact hk2.symm
    refine ⟨k', hfun, ?_⟩
    intro y
    have hy := perm3_right_inv k' y
    rw [hfun] at hy
    have := congrArg fInv hy
    rwa [hfL] at this
  rcases fin3_eq (f 0) with e0 | e0 | e0 <;>
  rcases fin3_eq (f 1) with e1 | e1 | e1 <;>
  rcases fin3_eq (f 2) with e2 | e2 | e2 <;>
  first
  | exact absurd (e0.trans e1.symm) h01
  | exact absurd (e0.trans e2.symm) h02
  | exact absurd (e1.trans e2.symm) h12
  | exact finish 0 e0 e1 e2
  | exact finish 1 e0 e1 e2
  | exact finish 2 e0 e1 e2
  | exact finish 3 e0 e1 e2
  | exact finish 4 e0 e1 e2
  | exact finish 5 e0 e1 e2

theorem permuteBundles_comp {m : Nat} (a : Fin m → Fin 3) (k k' : Fin 6) (idx : Fin 6)
    (_h1 : ∀ x, perm3Fun k' x = perm3Fun k (perm3Fun idx x))
    (h2 : ∀ y, perm3Inv k' y = perm3Inv idx (perm3Inv k y)) :
    permuteBundles (permuteBundles a (perm3Inv k)) (perm3Inv idx) =
      permuteBundles a (perm3Inv k') := by
  funext g
  simp [permuteBundles, h2]

theorem efx_after_swap_pair {m : Nat} {c : Fin 3 → Fin m → Rat} (hc : NonnegInstance m c)
    {b : Fin m → Fin 3} (hb : IsEFX c b)
    (idx : Fin 6) (u v w : Fin 3)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hfu : perm3Fun idx u = v) (hfv : perm3Fun idx v = u) (hfw : perm3Fun idx w = w)
    (hu_min : ∀ j, bundleCostFor c u v b ≤ bundleCostFor c u j b)
    (hv_min : ∀ j, bundleCostFor c v u b ≤ bundleCostFor c v j b) :
    IsEFX c (permuteBundles b (perm3Inv idx)) := by
  have hL := perm3_left_inv idx
  have hR := perm3_right_inv idx
  intro i j g hbg
  by_cases hiu : i = u
  · subst hiu
    apply efx_of_ef_row hc i
    · intro k
      rw [bundleCost_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR i,
          bundleCostFor_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR i k, hfu]
      exact hu_min (perm3Fun idx k)
    · exact hbg
  · by_cases hiv : i = v
    · subst hiv
      apply efx_of_ef_row hc i
      · intro k
        rw [bundleCost_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR i,
            bundleCostFor_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR i k, hfv]
        exact hv_min (perm3Fun idx k)
      · exact hbg
    · have hiw : i = w := by
        rcases fin3_eq i with rfl | rfl | rfl <;>
        rcases fin3_eq u with rfl | rfl | rfl <;>
        rcases fin3_eq v with rfl | rfl | rfl <;>
        rcases fin3_eq w with rfl | rfl | rfl <;>
        simp_all
      subst hiw
      exact efx_of_swap_other_pair hb (perm3Fun idx) (perm3Inv idx) hL hR i hfw j g hbg

theorem efx_after_cycle3 {m : Nat} {c : Fin 3 → Fin m → Rat} (hc : NonnegInstance m c)
    {b : Fin m → Fin 3}
    (idx : Fin 6)
    (h_ef : ∀ i, ∀ j, bundleCostFor c i (perm3Fun idx i) b ≤ bundleCostFor c i j b) :
    IsEFX c (permuteBundles b (perm3Inv idx)) := by
  have hL := perm3_left_inv idx
  have hR := perm3_right_inv idx
  intro i j g hbg
  apply efx_of_ef_row hc i
  · intro k
    rw [bundleCost_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR i,
        bundleCostFor_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR i k]
    exact h_ef i (perm3Fun idx k)
  · exact hbg

/-- Helper: best bundle `j` for agent `i` under `b`. -/
theorem exists_best_bundle (c : Fin 3 → Fin m → Rat) (b : Fin m → Fin 3) (i : Fin 3) :
    ∃ j : Fin 3, ∀ k : Fin 3, bundleCostFor c i j b ≤ bundleCostFor c i k b := by
  have hne : ∃ j, j ∈ allFin3 ∧ True := ⟨0, mem_allFin3 0, trivial⟩
  rcases exists_min_over_list allFin3 (fun _ => True) (fun j => bundleCostFor c i j b) hne with
    ⟨j, _, _, hj⟩
  exact ⟨j, fun k => hj k (mem_allFin3 k) trivial⟩

/-- **Top-Trading Cycle Elimination for `n = 3`**:
Every EFX allocation `a` admits a bundle permutation `b` that is still EFX,
has an envy-free agent `r`, and has no top-trading 2-cycle between the other two agents. -/
theorem efx_acyclic_envy {m : Nat} {c : Fin 3 → Fin m → Rat} (hc : NonnegInstance m c)
    (a : Fin m → Fin 3) (ha : IsEFX c a) :
    ∃ b : Fin m → Fin 3, IsEFX c b ∧
      ∃ r : Fin 3, (∀ j : Fin 3, bundleCost c r b ≤ bundleCostFor c r j b) ∧
      ∀ p q : Fin 3, p ≠ q → p ≠ r → q ≠ r →
        ¬ (bundleCostFor c p q b < bundleCostFor c p r b ∧
           bundleCostFor c p q b < bundleCost c p b ∧
           bundleCostFor c q p b < bundleCostFor c q r b ∧
           bundleCostFor c q p b < bundleCost c q b) := by
  have hne : ∃ k, k ∈ allFin6 ∧ IsEFX c (permuteBundles a (perm3Inv k)) := by
    refine ⟨0, mem_allFin6 0, ?_⟩
    have heq : permuteBundles a (perm3Inv 0) = a := by
      funext g; simp [permuteBundles, perm3Inv, perm3Fun]
    rwa [heq]
  rcases exists_min_over_list allFin6
      (fun k => IsEFX c (permuteBundles a (perm3Inv k)))
      (fun k => totalSocialCost c (permuteBundles a (perm3Inv k))) hne with
    ⟨kBest, _, hkOk, hkMin⟩
  let b := permuteBundles a (perm3Inv kBest)
  have swap_lt_contradiction (idx : Fin 6) (hb' : IsEFX c (permuteBundles b (perm3Inv idx)))
      (hlt : totalSocialCost c (permuteBundles b (perm3Inv idx)) < totalSocialCost c b) : False := by
    rcases perm3_comp_exists kBest (perm3Fun idx) (perm3Inv idx)
      (perm3_left_inv idx) (perm3_right_inv idx) with ⟨k', hk1, hk2⟩
    have heq : permuteBundles b (perm3Inv idx) = permuteBundles a (perm3Inv k') :=
      permuteBundles_comp a kBest k' idx hk1 hk2
    rw [heq] at hb' hlt
    have hle := hkMin k' (mem_allFin6 k') hb'
    exact absurd hlt (Rat.not_lt.mpr hle)
  -- Helper: swapping pair `idx` strictly reduces cost
  have swap_strict_lt (idx : Fin 6) (u v w : Fin 3)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hfu : perm3Fun idx u = v) (hfv : perm3Fun idx v = u) (hfw : perm3Fun idx w = w)
      (hu_lt : bundleCostFor c u v b < bundleCost c u b)
      (hv_lt : bundleCostFor c v u b < bundleCost c v b) :
      totalSocialCost c (permuteBundles b (perm3Inv idx)) < totalSocialCost c b := by
    have hL := perm3_left_inv idx
    have hR := perm3_right_inv idx
    have hcu : bundleCost c u (permuteBundles b (perm3Inv idx)) < bundleCost c u b := by
      rw [bundleCost_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR u, hfu]; exact hu_lt
    have hcv : bundleCost c v (permuteBundles b (perm3Inv idx)) < bundleCost c v b := by
      rw [bundleCost_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR v, hfv]; exact hv_lt
    have hcw : bundleCost c w (permuteBundles b (perm3Inv idx)) = bundleCost c w b := by
      rw [bundleCost_permuteBundles c b (perm3Fun idx) (perm3Inv idx) hL hR w, hfw]; rfl
    -- Reorder `totalSocialCost` cleanly by `u, v, w`:
    have hsum : ∀ x : Fin m → Fin 3, totalSocialCost c x = bundleCost c u x + bundleCost c v x + bundleCost c w x := by
      intro x
      rcases fin3_eq u with rfl | rfl | rfl <;>
      rcases fin3_eq v with rfl | rfl | rfl <;>
      rcases fin3_eq w with rfl | rfl | rfl <;>
      try (exfalso; first | exact huv rfl | exact huw rfl | exact hvw rfl)
      · rfl
      · unfold totalSocialCost; rw [Rat.add_assoc (bundleCost c 0 x), Rat.add_comm (bundleCost c 1 x), ← Rat.add_assoc]
      · unfold totalSocialCost; rw [Rat.add_comm (bundleCost c 0 x) (bundleCost c 1 x)]
      · unfold totalSocialCost; rw [Rat.add_comm (bundleCost c 0 x) (bundleCost c 1 x), Rat.add_assoc (bundleCost c 1 x), Rat.add_comm (bundleCost c 0 x), ← Rat.add_assoc]
      · unfold totalSocialCost; rw [Rat.add_comm (bundleCost c 0 x + bundleCost c 1 x) (bundleCost c 2 x), ← Rat.add_assoc]
      · unfold totalSocialCost; rw [Rat.add_comm (bundleCost c 0 x + bundleCost c 1 x) (bundleCost c 2 x),
          Rat.add_comm (bundleCost c 0 x) (bundleCost c 1 x), ← Rat.add_assoc]
    rw [hsum, hsum, hcw]
    exact rat_add_lt_of_lt_of_le (rat_add_lt_of_lt_of_le hcu (Rat.le_of_lt hcv)) Rat.le_refl
  -- First show `∃ r, ∀ j, bundleCost c r b ≤ bundleCostFor c r j b`
  have hex_ef : ∃ r : Fin 3, ∀ j : Fin 3, bundleCost c r b ≤ bundleCostFor c r j b := by
    apply Classical.byContradiction
    intro hno
    have h_env : ∀ i : Fin 3, ∃ j : Fin 3, bundleCostFor c i j b < bundleCost c i b ∧
        ∀ k : Fin 3, bundleCostFor c i j b ≤ bundleCostFor c i k b := by
      intro i
      rcases exists_best_bundle c b i with ⟨j, hj⟩
      refine ⟨j, ?_, hj⟩
      apply Classical.byContradiction
      intro hnot
      have hle : bundleCost c i b ≤ bundleCostFor c i j b := Rat.not_lt.mp hnot
      exact hno ⟨i, fun k => Rat.le_trans hle (hj k)⟩
    rcases h_env 0 with ⟨t0, ht0_lt, ht0_min⟩
    rcases h_env 1 with ⟨t1, ht1_lt, ht1_min⟩
    rcases h_env 2 with ⟨t2, ht2_lt, ht2_min⟩
    have h0ne : t0 ≠ 0 := fun h => by rw [h] at ht0_lt; exact absurd ht0_lt (Rat.not_lt.mpr Rat.le_refl)
    have h1ne : t1 ≠ 1 := fun h => by rw [h] at ht1_lt; exact absurd ht1_lt (Rat.not_lt.mpr Rat.le_refl)
    have h2ne : t2 ≠ 2 := fun h => by rw [h] at ht2_lt; exact absurd ht2_lt (Rat.not_lt.mpr Rat.le_refl)
    rcases fin3_eq t0 with e0 | e0 | e0 <;>
    rcases fin3_eq t1 with e1 | e1 | e1 <;>
    rcases fin3_eq t2 with e2 | e2 | e2
    all_goals try (exfalso; first | exact h0ne e0 | exact h1ne e1 | exact h2ne e2)
    · -- t0=1, t1=0
      rw [e0] at ht0_lt ht0_min; rw [e1] at ht1_lt ht1_min
      exact swap_lt_contradiction 1
        (efx_after_swap_pair hc hkOk 1 0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl ht0_min ht1_min)
        (swap_strict_lt 1 0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl ht0_lt ht1_lt)
    · -- t0=1, t1=0, t2=1
      rw [e0] at ht0_lt ht0_min; rw [e1] at ht1_lt ht1_min
      exact swap_lt_contradiction 1
        (efx_after_swap_pair hc hkOk 1 0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl ht0_min ht1_min)
        (swap_strict_lt 1 0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl ht0_lt ht1_lt)
    · -- t0=1, t1=2, t2=0 -> 3-cycle perm 4
      rw [e0] at ht0_lt ht0_min; rw [e1] at ht1_lt ht1_min; rw [e2] at ht2_lt ht2_min
      have hefx : IsEFX c (permuteBundles b (perm3Inv 4)) := by
        apply efx_after_cycle3 hc 4
        intro i k
        rcases fin3_eq i with rfl | rfl | rfl
        · exact ht0_min k
        · exact ht1_min k
        · exact ht2_min k
      have hlt : totalSocialCost c (permuteBundles b (perm3Inv 4)) < totalSocialCost c b := by
        have hL := perm3_left_inv 4; have hR := perm3_right_inv 4
        unfold totalSocialCost
        rw [bundleCost_permuteBundles c b (perm3Fun 4) (perm3Inv 4) hL hR 0,
            bundleCost_permuteBundles c b (perm3Fun 4) (perm3Inv 4) hL hR 1,
            bundleCost_permuteBundles c b (perm3Fun 4) (perm3Inv 4) hL hR 2]
        exact rat_add_lt_of_lt_of_le (rat_add_lt_of_lt_of_le ht0_lt (Rat.le_of_lt ht1_lt)) (Rat.le_of_lt ht2_lt)
      exact swap_lt_contradiction 4 hefx hlt
    · -- t0=1, t1=2, t2=1
      rw [e1] at ht1_lt ht1_min; rw [e2] at ht2_lt ht2_min
      exact swap_lt_contradiction 3
        (efx_after_swap_pair hc hkOk 3 1 2 0 (by decide) (by decide) (by decide) rfl rfl rfl ht1_min ht2_min)
        (swap_strict_lt 3 1 2 0 (by decide) (by decide) (by decide) rfl rfl rfl ht1_lt ht2_lt)
    · -- t0=2, t1=0, t2=0
      rw [e0] at ht0_lt ht0_min; rw [e2] at ht2_lt ht2_min
      exact swap_lt_contradiction 2
        (efx_after_swap_pair hc hkOk 2 0 2 1 (by decide) (by decide) (by decide) rfl rfl rfl ht0_min ht2_min)
        (swap_strict_lt 2 0 2 1 (by decide) (by decide) (by decide) rfl rfl rfl ht0_lt ht2_lt)
    · -- t0=2, t1=0, t2=1 -> 3-cycle perm 5
      rw [e0] at ht0_lt ht0_min; rw [e1] at ht1_lt ht1_min; rw [e2] at ht2_lt ht2_min
      have hefx : IsEFX c (permuteBundles b (perm3Inv 5)) := by
        apply efx_after_cycle3 hc 5
        intro i k
        rcases fin3_eq i with rfl | rfl | rfl
        · exact ht0_min k
        · exact ht1_min k
        · exact ht2_min k
      have hlt : totalSocialCost c (permuteBundles b (perm3Inv 5)) < totalSocialCost c b := by
        have hL := perm3_left_inv 5; have hR := perm3_right_inv 5
        unfold totalSocialCost
        rw [bundleCost_permuteBundles c b (perm3Fun 5) (perm3Inv 5) hL hR 0,
            bundleCost_permuteBundles c b (perm3Fun 5) (perm3Inv 5) hL hR 1,
            bundleCost_permuteBundles c b (perm3Fun 5) (perm3Inv 5) hL hR 2]
        exact rat_add_lt_of_lt_of_le (rat_add_lt_of_lt_of_le ht0_lt (Rat.le_of_lt ht1_lt)) (Rat.le_of_lt ht2_lt)
      exact swap_lt_contradiction 5 hefx hlt
    · -- t0=2, t1=2, t2=0
      rw [e0] at ht0_lt ht0_min; rw [e2] at ht2_lt ht2_min
      exact swap_lt_contradiction 2
        (efx_after_swap_pair hc hkOk 2 0 2 1 (by decide) (by decide) (by decide) rfl rfl rfl ht0_min ht2_min)
        (swap_strict_lt 2 0 2 1 (by decide) (by decide) (by decide) rfl rfl rfl ht0_lt ht2_lt)
    · -- t0=2, t1=2, t2=1
      rw [e1] at ht1_lt ht1_min; rw [e2] at ht2_lt ht2_min
      exact swap_lt_contradiction 3
        (efx_after_swap_pair hc hkOk 3 1 2 0 (by decide) (by decide) (by decide) rfl rfl rfl ht1_min ht2_min)
        (swap_strict_lt 3 1 2 0 (by decide) (by decide) (by decide) rfl rfl rfl ht1_lt ht2_lt)
  rcases hex_ef with ⟨r, hr_ef⟩
  refine ⟨b, hkOk, r, hr_ef, ?_⟩
  intro p q hpq hpr hqr ⟨hp1, hp2, hq1, hq2⟩
  have fin3_third (x y z w : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hwx : w ≠ x) (hwy : w ≠ y) : w = z := by
    rcases fin3_eq x with rfl | rfl | rfl <;>
    rcases fin3_eq y with rfl | rfl | rfl <;>
    rcases fin3_eq z with rfl | rfl | rfl <;>
    rcases fin3_eq w with rfl | rfl | rfl <;>
    simp_all
  have hp_min : ∀ j, bundleCostFor c p q b ≤ bundleCostFor c p j b := by
    intro j
    by_cases hjq : j = q
    · subst hjq; exact Rat.le_refl
    · by_cases hjr : j = r
      · subst hjr; exact Rat.le_of_lt hp1
      · have hjp : j = p := fin3_third q r p j hqr hpq.symm hpr.symm hjq hjr
        subst hjp; exact Rat.le_of_lt hp2
  have hq_min : ∀ j, bundleCostFor c q p b ≤ bundleCostFor c q j b := by
    intro j
    by_cases hjp : j = p
    · subst hjp; exact Rat.le_refl
    · by_cases hjr : j = r
      · subst hjr; exact Rat.le_of_lt hq1
      · have hjq : j = q := fin3_third p r q j hpr hpq hqr.symm hjp hjr
        subst hjq; exact Rat.le_of_lt hq2
  have hex_swap : ∃ idx : Fin 6, perm3Fun idx p = q ∧ perm3Fun idx q = p ∧ perm3Fun idx r = r := by
    rcases fin3_eq p with rfl | rfl | rfl <;>
    rcases fin3_eq q with rfl | rfl | rfl <;>
    rcases fin3_eq r with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq
      | exact absurd rfl hpr
      | exact absurd rfl hqr
      | exact ⟨1, rfl, rfl, rfl⟩
      | exact ⟨2, rfl, rfl, rfl⟩
      | exact ⟨3, rfl, rfl, rfl⟩
  rcases hex_swap with ⟨idx, hfp, hfq, hfr⟩
  have hefx := efx_after_swap_pair hc hkOk idx p q r hpq hpr hqr hfp hfq hfr hp_min hq_min
  have hlt := swap_strict_lt idx p q r hpq hpr hqr hfp hfq hfr hp2 hq2
  exact swap_lt_contradiction idx hefx hlt

-- ============================================================================
-- 3. Shared-Cheapest-Chore Insertion Lemma (n = 3)
-- ============================================================================

def extendAlloc {m : Nat} (gStar : Fin (m + 1)) (b : Fin m → Fin 3) (ownerStar : Fin 3)
    (g : Fin (m + 1)) : Fin 3 :=
  if h : g = gStar then ownerStar else b (unskipAt gStar g h)

theorem bundleCostFor_extendAlloc {m : Nat} (c : Fin 3 → Fin (m + 1) → Rat)
    (gStar : Fin (m + 1)) (b : Fin m → Fin 3) (ownerStar i j : Fin 3) :
    bundleCostFor c i j (extendAlloc gStar b ownerStar) =
      bundleCostFor (fun u x => c u (skipAt gStar x)) i j b +
        (if ownerStar == j then c i gStar else 0) := by
  unfold bundleCostFor extendAlloc
  rw [ratSum_extract gStar]
  have h0 : (if (if h : gStar = gStar then ownerStar else b (unskipAt gStar gStar h)) == j
      then c i gStar else 0) = (if ownerStar == j then c i gStar else 0) := by simp
  have hrest : ratSum m (fun x =>
      if (if h : skipAt gStar x = gStar then ownerStar else b (unskipAt gStar (skipAt gStar x) h)) == j
      then c i (skipAt gStar x) else 0) =
      ratSum m (fun x => if b x == j then c i (skipAt gStar x) else 0) := by
    apply ratSum_congr
    intro x
    have hne : skipAt gStar x ≠ gStar := skipAt_ne gStar x
    simp [hne, unskipAt_skipAt]
  rw [h0, hrest, Rat.add_comm]

theorem bundleCostWithout_extendAlloc_star {m : Nat} (c : Fin 3 → Fin (m + 1) → Rat)
    (gStar : Fin (m + 1)) (b : Fin m → Fin 3) (ownerStar i : Fin 3) :
    bundleCostWithout c i (extendAlloc gStar b ownerStar) gStar =
      bundleCostFor (fun u x => c u (skipAt gStar x)) i i b := by
  unfold bundleCostWithout bundleCostFor extendAlloc
  rw [ratSum_extract gStar]
  have h0 : (if (if h : gStar = gStar then ownerStar else b (unskipAt gStar gStar h)) == i &&
      gStar != gStar then c i gStar else 0) = 0 := by simp
  have hrest : ratSum m (fun x =>
      if (if h : skipAt gStar x = gStar then ownerStar else b (unskipAt gStar (skipAt gStar x) h)) == i &&
         skipAt gStar x != gStar
      then c i (skipAt gStar x) else 0) =
      ratSum m (fun x => if b x == i then c i (skipAt gStar x) else 0) := by
    apply ratSum_congr
    intro x
    have hne : skipAt gStar x ≠ gStar := skipAt_ne gStar x
    have hneB : (skipAt gStar x != gStar) = true := bne_iff_ne.mpr hne
    simp [hne, hneB, unskipAt_skipAt]
  rw [h0, hrest, Rat.add_comm 0, Rat.add_zero]

theorem bundleCostWithout_extendAlloc_other {m : Nat} (c : Fin 3 → Fin (m + 1) → Rat)
    (gStar : Fin (m + 1)) (b : Fin m → Fin 3) (ownerStar i : Fin 3)
    {g : Fin (m + 1)} (hg : g ≠ gStar) :
    bundleCostWithout c i (extendAlloc gStar b ownerStar) g =
      bundleCostWithout (fun u x => c u (skipAt gStar x)) i b (unskipAt gStar g hg) +
        (if ownerStar == i then c i gStar else 0) := by
  unfold bundleCostWithout extendAlloc
  rw [ratSum_extract gStar]
  have hgB : (gStar != g) = true := bne_iff_ne.mpr hg.symm
  have h0 : (if (if h : gStar = gStar then ownerStar else b (unskipAt gStar gStar h)) == i &&
      gStar != g then c i gStar else 0) = (if ownerStar == i then c i gStar else 0) := by
    simp [hgB]
  have hrest : ratSum m (fun x =>
      if (if h : skipAt gStar x = gStar then ownerStar else b (unskipAt gStar (skipAt gStar x) h)) == i &&
         skipAt gStar x != g
      then c i (skipAt gStar x) else 0) =
      ratSum m (fun x =>
        if b x == i && x != unskipAt gStar g hg then c i (skipAt gStar x) else 0) := by
    apply ratSum_congr
    intro x
    have hne : skipAt gStar x ≠ gStar := skipAt_ne gStar x
    have hxB : (skipAt gStar x != g) = (x != unskipAt gStar g hg) := by
      cases h1 : x == unskipAt gStar g hg with
      | true =>
        have h1' := beq_iff_eq.mp h1
        have hs : skipAt gStar x = g := by rw [h1', skipAt_unskipAt]
        simp [hs]
        exact h1'
      | false =>
        have h1' : x ≠ unskipAt gStar g hg := fun heq => by subst heq; simp at h1
        have hs : skipAt gStar x ≠ g := fun heq => h1' (by
          have hcon := unskipAt_congr gStar (skipAt gStar x) g heq hne hg
          rwa [unskipAt_skipAt] at hcon)
        simp [bne_iff_ne.mpr hs]
        exact h1'
    simp [hne, unskipAt_skipAt, hxB]
  rw [h0, hrest, Rat.add_comm]

/-- Core helper for inserting `gStar` into bundle `kStar` after permuting bundles by `π`. -/
theorem isEFX_extend_with_perm {m : Nat} {c : Fin 3 → Fin (m + 1) → Rat}
    (hc : NonnegInstance (m + 1) c) (gStar : Fin (m + 1))
    {b : Fin m → Fin 3} (hb : IsEFX (fun u x => c u (skipAt gStar x)) b)
    (π πInv : Fin 3 → Fin 3) (hL : ∀ x, πInv (π x) = x) (hR : ∀ y, π (πInv y) = y)
    (kStar : Fin 3)
    (h_agent : ∀ i : Fin 3,
      (π i = i ∧ kStar ≠ i) ∨
      (kStar ≠ π i ∧ ∀ j' : Fin 3,
        bundleCostFor (fun u x => c u (skipAt gStar x)) i (π i) b ≤
          bundleCostFor (fun u x => c u (skipAt gStar x)) i j' b +
            (if kStar == j' then c i gStar else 0)) ∨
      (kStar = π i ∧ (∀ g : Fin (m + 1), c i gStar ≤ c i g) ∧ ∀ j' : Fin 3,
        bundleCostFor (fun u x => c u (skipAt gStar x)) i (π i) b ≤
          bundleCostFor (fun u x => c u (skipAt gStar x)) i j' b)) :
    IsEFX c (extendAlloc gStar (permuteBundles b πInv) (πInv kStar)) := by
  let c' := fun u x => c u (skipAt gStar x)
  let bπ := permuteBundles b πInv
  have hc' : NonnegInstance m c' := fun u x => hc u (skipAt gStar x)
  have hbπ : ∀ i, ∀ g : Fin m, bπ g = i → b g = π i := by
    intro i g hpg
    have := congrArg π hpg
    dsimp [bπ, permuteBundles] at this
    rwa [hR] at this
  intro i j g hagi
  have hRHS : bundleCostFor c i j (extendAlloc gStar bπ (πInv kStar)) =
      bundleCostFor c' i (π j) b + (if kStar == π j then c i gStar else 0) := by
    rw [bundleCostFor_extendAlloc c gStar bπ (πInv kStar) i j,
        bundleCostFor_permuteBundles c' b π πInv hL hR i j]
    simp [beq_perm_iff π πInv hL hR kStar j]
  have hRHS_ge : bundleCostFor c' i (π j) b ≤ bundleCostFor c i j (extendAlloc gStar bπ (πInv kStar)) := by
    rw [hRHS]
    apply rat_le_add_of_nonneg_right
    split
    · exact hc i gStar
    · exact Rat.le_refl
  by_cases hgStar : g = gStar
  · rw [hgStar] at hagi
    have hk_eq : πInv kStar = i := by simpa [extendAlloc] using hagi
    have hki : kStar = π i := by
      have := congrArg π hk_eq
      rwa [hR] at this
    rw [hgStar, bundleCostWithout_extendAlloc_star c gStar bπ (πInv kStar) i,
        bundleCostFor_permuteBundles c' b π πInv hL hR i i]
    rcases h_agent i with ⟨hfix, hne⟩ | ⟨hne, _⟩ | ⟨_, _, hef⟩
    · exact absurd (hki.trans hfix) hne
    · exact absurd hki hne
    · exact Rat.le_trans (hef (π j)) hRHS_ge
  · have hbg : b (unskipAt gStar g hgStar) = π i := by
      have hpg : bπ (unskipAt gStar g hgStar) = i := by
        simpa [extendAlloc, hgStar] using hagi
      exact hbπ i _ hpg
    rw [bundleCostWithout_extendAlloc_other c gStar bπ (πInv kStar) i hgStar]
    have hwithout_eq : bundleCostWithout c' i bπ (unskipAt gStar g hgStar) =
        ratSum m (fun x => if b x == π i && x != unskipAt gStar g hgStar then c' i x else 0) := by
      unfold bundleCostWithout bπ permuteBundles
      apply ratSum_congr
      intro x
      simp [beq_perm_iff π πInv hL hR (b x) i]
    have hwithout_sub :
        ratSum m (fun x => if b x == π i && x != unskipAt gStar g hgStar then c' i x else 0) =
          bundleCostFor c' i (π i) b - c' i (unskipAt gStar g hgStar) := by
      unfold bundleCostFor
      have hdiff : ratSum m (fun x => if b x == π i && x != unskipAt gStar g hgStar then c' i x else 0) +
          c' i (unskipAt gStar g hgStar) =
          ratSum m (fun x => if b x == π i then c' i x else 0) := by
        cases m with
        | zero => exact (unskipAt gStar g hgStar).elim0
        | succ m' =>
          let u := unskipAt gStar g hgStar
          rw [ratSum_extract u (fun x => if b x == π i && x != u then c' i x else 0),
              ratSum_extract u (fun x => if b x == π i then c' i x else 0)]
          have h0 : (if b u == π i && u != u then c' i u else 0) = 0 := by simp
          have hbu : (b u == π i) = true := beq_iff_eq.mpr hbg
          have h1 : (if b u == π i then c' i u else 0) = c' i u := by simp [hbu]
          have hrest : (fun j => if b (skipAt u j) == π i && skipAt u j != u then c' i (skipAt u j) else 0) =
              (fun j => if b (skipAt u j) == π i then c' i (skipAt u j) else 0) := by
            funext j
            have hne : (skipAt u j != u) = true := bne_iff_ne.mpr (skipAt_ne u j)
            simp [hne]
          rw [h0, h1, hrest, Rat.add_comm 0, Rat.add_zero, Rat.add_comm (c' i u)]
      rw [← hdiff, rat_add_sub_cancel]
    rw [hwithout_eq, beq_perm_iff π πInv hL hR kStar i]
    rcases h_agent i with ⟨hfix, hne⟩ | ⟨hne, hef⟩ | ⟨heq, hmin, hef⟩
    · have hneB : (kStar == π i) = false := by
        rw [hfix]
        apply Bool.eq_false_iff.mpr
        intro ht; exact hne (beq_iff_eq.mp ht)
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
      have h_eq : ratSum m (fun x => if b x == π i && x != unskipAt gStar g hgStar then c' i x else 0) =
          bundleCostWithout c' i b (unskipAt gStar g hgStar) := by
        unfold bundleCostWithout
        apply ratSum_congr
        intro x
        rw [hfix]
      rw [h_eq]
      have hb_orig : bundleCostWithout c' i b (unskipAt gStar g hgStar) ≤ bundleCostFor c' i (π j) b := by
        exact hb i (π j) (unskipAt gStar g hgStar) (by rwa [← hfix])
      exact Rat.le_trans hb_orig hRHS_ge
    · have hneB : (kStar == π i) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht; exact hne (beq_iff_eq.mp ht)
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
      rw [hwithout_sub, hRHS]
      exact Rat.le_trans (rat_sub_le_self (hc' i _)) (hef (π j))
    · have heqB : (kStar == π i) = true := beq_iff_eq.mpr heq
      simp only [heqB, ↓reduceIte]
      rw [hwithout_sub]
      have hcmin : c i gStar ≤ c' i (unskipAt gStar g hgStar) := by
        dsimp [c']
        exact hmin _
      have hsub_le : bundleCostFor c' i (π i) b - c' i (unskipAt gStar g hgStar) + c i gStar ≤
          bundleCostFor c' i (π i) b := by
        rw [Rat.sub_eq_add_neg, Rat.add_assoc]
        have hle : -(c' i (unskipAt gStar g hgStar)) + c i gStar ≤ 0 := by
          have := Rat.add_le_add_left (c := -(c' i (unskipAt gStar g hgStar))) |>.mpr hcmin
          have h0 : -(c' i (unskipAt gStar g hgStar)) + c' i (unskipAt gStar g hgStar) = 0 := by
            rw [Rat.add_comm]; exact Rat.add_neg_cancel _
          rwa [h0] at this
        have := Rat.add_le_add_left (c := bundleCostFor c' i (π i) b) |>.mpr hle
        rwa [Rat.add_zero] at this
      exact Rat.le_trans (Rat.le_trans hsub_le (hef (π j))) hRHS_ge

/-- **Shared-Cheapest-Chore Insertion Lemma for `n = 3`**:
If every `(3, m)` instance has an EFX allocation and two distinct agents `p ≠ q` share a cheapest chore `g*`
in a `(3, m + 1)` instance, then that `(3, m + 1)` instance has an EFX allocation. -/
theorem efx_insertion_shared_cheapest {m : Nat} (h_prev : AllEFX m)
    {c : Fin 3 → Fin (m + 1) → Rat} (hc : NonnegInstance (m + 1) c)
    (p q : Fin 3) (hpq : p ≠ q) (gStar : Fin (m + 1))
    (hp_cheap : ∀ g : Fin (m + 1), c p gStar ≤ c p g)
    (hq_cheap : ∀ g : Fin (m + 1), c q gStar ≤ c q g) :
    ∃ a : Fin (m + 1) → Fin 3, IsEFX c a := by
  let c' : Fin 3 → Fin m → Rat := fun u x => c u (skipAt gStar x)
  have hc' : NonnegInstance m c' := fun u x => hc u (skipAt gStar x)
  rcases h_prev c' hc' with ⟨a0, ha0⟩
  rcases efx_acyclic_envy hc' a0 ha0 with ⟨b, hb, r, hr_ef, h_no2cyc⟩
  -- Case 1: `p` envies nobody
  by_cases hp_ef : ∀ j : Fin 3, bundleCost c' p b ≤ bundleCostFor c' p j b
  · refine ⟨extendAlloc gStar (permuteBundles b (perm3Inv 0)) (perm3Inv 0 p), ?_⟩
    apply isEFX_extend_with_perm hc gStar hb (perm3Fun 0) (perm3Inv 0)
      (perm3_left_inv 0) (perm3_right_inv 0) p
    intro i
    by_cases hip : i = p
    · subst hip; right; right; exact ⟨rfl, hp_cheap, hp_ef⟩
    · left; exact ⟨rfl, fun heq => hip heq.symm⟩
  · -- Case 2: `q` envies nobody
    by_cases hq_ef : ∀ j : Fin 3, bundleCost c' q b ≤ bundleCostFor c' q j b
    · refine ⟨extendAlloc gStar (permuteBundles b (perm3Inv 0)) (perm3Inv 0 q), ?_⟩
      apply isEFX_extend_with_perm hc gStar hb (perm3Fun 0) (perm3Inv 0)
        (perm3_left_inv 0) (perm3_right_inv 0) q
      intro i
      by_cases hiq : i = q
      · subst hiq; right; right; exact ⟨rfl, hq_cheap, hq_ef⟩
      · left; exact ⟨rfl, fun heq => hiq heq.symm⟩
    · -- Case 3: both `p` and `q` envy somebody, so `r ≠ p` and `r ≠ q`
      have hpr : p ≠ r := fun h => by subst h; exact hp_ef hr_ef
      have hqr : q ≠ r := fun h => by subst h; exact hq_ef hr_ef
      -- Subcase 3a: giving `gStar` directly to `r` gives an EFX allocation
      by_cases hr_ins : IsEFX c (extendAlloc gStar b r)
      · exact ⟨extendAlloc gStar b r, hr_ins⟩
      · -- Subcase 3b: `r` breaks EFX with `X_r ∪ {gStar}`, so `min(c_r(X_p), c_r(X_q)) < c_r(X_r ∪ {gStar})`
        have hr_viol : ∃ j0 : Fin 3, j0 ≠ r ∧ bundleCostFor c' r j0 b < bundleCost c' r b + c r gStar := by
          apply Classical.byContradiction
          intro hno
          apply hr_ins
          intro i j g hagi
          by_cases hir : i = r
          · have hle_rhs : ∀ k, bundleCost c' r b + c r gStar ≤ bundleCostFor c r k (extendAlloc gStar b r) := by
              intro k
              rw [bundleCostFor_extendAlloc c gStar b r r k]
              by_cases hkr : k = r
              · rw [hkr]
                have hk_le : bundleCost c' r b + c r gStar ≤ bundleCostFor c' r r b + c r gStar :=
                  Rat.le_refl
                simpa using hk_le
              · have hnot : ¬ (bundleCostFor c' r k b < bundleCost c' r b + c r gStar) :=
                  fun hlt => hno ⟨k, hkr, hlt⟩
                have hle' := Rat.not_lt.mp hnot
                have hneB : (r == k) = false := Bool.eq_false_iff.mpr (fun heq => hkr (beq_iff_eq.mp heq).symm)
                simpa [hneB, Rat.add_zero] using hle'
            rw [hir] at hagi ⊢
            by_cases hgs : g = gStar
            · rw [hgs, bundleCostWithout_extendAlloc_star]
              exact Rat.le_trans (rat_le_add_of_nonneg_right (hc r gStar)) (hle_rhs j)
            · rw [bundleCostWithout_extendAlloc_other c gStar b r r hgs]
              have hbr : b (unskipAt gStar g hgs) = r := by simpa [extendAlloc, hgs] using hagi
              have hle_without : bundleCostWithout c' r b (unskipAt gStar g hgs) + c r gStar ≤
                  bundleCost c' r b + c r gStar := by
                apply rat_add_le_add_right.mpr
                exact hb r r (unskipAt gStar g hgs) hbr
              have hself : (if r == r then c r gStar else 0) = c r gStar := by simp
              rw [hself]
              exact Rat.le_trans hle_without (hle_rhs j)
          · have hgs : g ≠ gStar := fun heq => by
              rw [heq] at hagi
              have : r = i := by simpa [extendAlloc] using hagi
              exact hir this.symm
            have hbi : b (unskipAt gStar g hgs) = i := by simpa [extendAlloc, hgs] using hagi
            rw [bundleCostWithout_extendAlloc_other c gStar b r i hgs,
                bundleCostFor_extendAlloc c gStar b r i j]
            have hneB : (r == i) = false := Bool.eq_false_iff.mpr (fun heq => hir (beq_iff_eq.mp heq).symm)
            simp only [hneB, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
            have hle_rhs : bundleCostFor c' i j b ≤ bundleCostFor c' i j b + (if r == j then c i gStar else 0) := by
              apply rat_le_add_of_nonneg_right
              split
              · exact hc i gStar
              · exact Rat.le_refl
            exact Rat.le_trans (hb i j (unskipAt gStar g hgs) hbi) hle_rhs
        -- Pick `jS ∈ {p, q}` minimizing `bundleCostFor c' r · b`, and `kS` the other in `{p, q}`
        have hex_jk : ∃ jS kS : Fin 3, (jS = p ∧ kS = q ∨ jS = q ∧ kS = p) ∧
            bundleCostFor c' r jS b ≤ bundleCostFor c' r kS b ∧
            bundleCostFor c' r jS b < bundleCost c' r b + c r gStar := by
          rcases hr_viol with ⟨j0, hj0_ne, hj0⟩
          by_cases hle : bundleCostFor c' r p b ≤ bundleCostFor c' r q b
          · refine ⟨p, q, Or.inl ⟨rfl, rfl⟩, hle, ?_⟩
            by_cases h0p : j0 = p
            · rwa [h0p] at hj0
            · have h0q : j0 = q := fin3_third p r q j0 hpr hpq hqr.symm h0p hj0_ne
              rw [h0q] at hj0
              exact rat_lt_of_le_of_lt hle hj0
          · have hlt := Rat.not_le.mp hle
            refine ⟨q, p, Or.inr ⟨rfl, rfl⟩, Rat.le_of_lt hlt, ?_⟩
            by_cases h0q : j0 = q
            · rwa [h0q] at hj0
            · have h0p : j0 = p := fin3_third q r p j0 hqr hpq.symm hpr.symm h0q hj0_ne
              rw [h0p] at hj0
              exact rat_lt_of_le_of_lt (Rat.le_of_lt hlt) hj0
        rcases hex_jk with ⟨jS, kS, hpair, hr_le, hr_lt⟩
        have hjS_ne_kS : jS ≠ kS := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hpq | exact hpq.symm
        have hjS_ne_r : jS ≠ r := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hpr | exact hqr
        have hkS_ne_r : kS ≠ r := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hqr | exact hpr
        have hjS_cheap : ∀ g, c jS gStar ≤ c jS g := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hp_cheap | exact hq_cheap
        have hkS_cheap : ∀ g, c kS gStar ≤ c kS g := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hq_cheap | exact hp_cheap
        have hjS_nEF : ¬ ∀ j, bundleCost c' jS b ≤ bundleCostFor c' jS j b := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hp_ef | exact hq_ef
        have hkS_nEF : ¬ ∀ j, bundleCost c' kS b ≤ bundleCostFor c' kS j b := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hq_ef | exact hp_ef
        have hr_bound : ∀ j' : Fin 3,
            bundleCostFor c' r jS b ≤ bundleCostFor c' r j' b + (if r == j' then c r gStar else 0) := by
          intro j'
          by_cases hj'j : j' = jS
          · rw [hj'j]
            apply rat_le_add_of_nonneg_right
            split
            · exact hc r gStar
            · exact Rat.le_refl
          · by_cases hj'k : j' = kS
            · rw [hj'k]
              apply Rat.le_trans hr_le
              apply rat_le_add_of_nonneg_right
              split
              · exact hc r gStar
              · exact Rat.le_refl
            · have hj'r : j' = r := fin3_third jS kS r j' hjS_ne_kS hjS_ne_r hkS_ne_r hj'j hj'k
              rw [hj'r]
              have hself : (if r == r then c r gStar else 0) = c r gStar := by simp
              rw [hself]
              exact Rat.le_of_lt hr_lt
        -- Split on whether `jS` prefers `X_r` at least as much as `X_{kS}`
        by_cases hjS_pref_r : bundleCostFor c' jS r b ≤ bundleCostFor c' jS kS b
        · -- Subcase 3b-i: swap `r ↔ jS` and give `gStar` to `jS` (who holds `X_r`):
          -- `π r = jS, π jS = r, π kS = kS, kStar = r`
          have hjS_lt_self : bundleCostFor c' jS r b < bundleCost c' jS b := by
            apply Classical.byContradiction
            intro hnot
            apply hjS_nEF
            have hle_self : bundleCost c' jS b ≤ bundleCostFor c' jS r b := Rat.not_lt.mp hnot
            intro j'
            by_cases hj'j : j' = jS
            · rw [hj'j]; exact Rat.le_refl
            · by_cases hj'r : j' = r
              · rw [hj'r]; exact hle_self
              · have hj'k : j' = kS := fin3_third jS r kS j' hjS_ne_r hjS_ne_kS hkS_ne_r.symm hj'j hj'r
                rw [hj'k]; exact Rat.le_trans hle_self hjS_pref_r
          have hex_idx : ∃ idx : Fin 6, perm3Fun idx r = jS ∧ perm3Fun idx jS = r ∧ perm3Fun idx kS = kS := by
            rcases fin3_eq r with rfl | rfl | rfl <;>
            rcases fin3_eq jS with rfl | rfl | rfl <;>
            rcases fin3_eq kS with rfl | rfl | rfl <;>
            first
              | exact absurd rfl hjS_ne_r.symm
              | exact absurd rfl hkS_ne_r.symm
              | exact absurd rfl hjS_ne_kS
              | exact ⟨1, rfl, rfl, rfl⟩
              | exact ⟨2, rfl, rfl, rfl⟩
              | exact ⟨3, rfl, rfl, rfl⟩
          rcases hex_idx with ⟨idx, hfr, hfj, hfk⟩
          refine ⟨extendAlloc gStar (permuteBundles b (perm3Inv idx)) (perm3Inv idx r), ?_⟩
          apply isEFX_extend_with_perm hc gStar hb (perm3Fun idx) (perm3Inv idx)
            (perm3_left_inv idx) (perm3_right_inv idx) r
          intro i
          by_cases hir : i = r
          · rw [hir, hfr]
            right; left
            refine ⟨hjS_ne_r.symm, hr_bound⟩
          · by_cases hij : i = jS
            · rw [hij, hfj]
              right; right
              refine ⟨rfl, hjS_cheap, ?_⟩
              intro j'
              by_cases hj'r : j' = r
              · rw [hj'r]; exact Rat.le_refl
              · by_cases hj'k : j' = kS
                · rw [hj'k]; exact hjS_pref_r
                · have hj'j : j' = jS := fin3_third r kS jS j' hkS_ne_r.symm hjS_ne_r.symm hjS_ne_kS.symm hj'r hj'k
                  rw [hj'j]; exact Rat.le_of_lt hjS_lt_self
            · have hik : i = kS := fin3_third r jS kS i hjS_ne_r.symm hkS_ne_r.symm hjS_ne_kS hir hij
              rw [hik]
              left
              exact ⟨hfk, hkS_ne_r.symm⟩
        · -- Subcase 3b-ii: `jS` strictly prefers `X_{kS}` over `X_r`; 2-cycle freedom forces `kS` to prefer `X_r`!
          -- Use 3-cycle `π r = jS, π jS = kS, π kS = r, kStar = r` (`gStar` goes to `kS` holding `X_r`).
          have hjS_lt_r : bundleCostFor c' jS kS b < bundleCostFor c' jS r b := Rat.not_le.mp hjS_pref_r
          have hjS_lt_self : bundleCostFor c' jS kS b < bundleCost c' jS b := by
            apply Classical.byContradiction
            intro hnot
            apply hjS_nEF
            have hle_self : bundleCost c' jS b ≤ bundleCostFor c' jS kS b := Rat.not_lt.mp hnot
            intro j'
            by_cases hj'j : j' = jS
            · rw [hj'j]; exact Rat.le_refl
            · by_cases hj'k : j' = kS
              · rw [hj'k]; exact hle_self
              · have hj'r : j' = r := fin3_third jS kS r j' hjS_ne_kS hjS_ne_r hkS_ne_r hj'j hj'k
                rw [hj'r]; exact Rat.le_of_lt (rat_lt_of_le_of_lt hle_self hjS_lt_r)
          have hkS_pref_r : bundleCostFor c' kS r b ≤ bundleCostFor c' kS jS b := by
            apply Classical.byContradiction
            intro hnot
            have hkS_lt_r : bundleCostFor c' kS jS b < bundleCostFor c' kS r b := Rat.not_le.mp hnot
            have hkS_lt_self : bundleCostFor c' kS jS b < bundleCost c' kS b := by
              apply Classical.byContradiction
              intro hnot2
              apply hkS_nEF
              have hle_self : bundleCost c' kS b ≤ bundleCostFor c' kS jS b := Rat.not_lt.mp hnot2
              intro j'
              by_cases hj'k : j' = kS
              · rw [hj'k]; exact Rat.le_refl
              · by_cases hj'j : j' = jS
                · rw [hj'j]; exact hle_self
                · have hj'r : j' = r := fin3_third kS jS r j' hjS_ne_kS.symm hkS_ne_r hjS_ne_r hj'k hj'j
                  rw [hj'r]; exact Rat.le_of_lt (rat_lt_of_le_of_lt hle_self hkS_lt_r)
            exact h_no2cyc jS kS hjS_ne_kS hjS_ne_r hkS_ne_r ⟨hjS_lt_r, hjS_lt_self, hkS_lt_r, hkS_lt_self⟩
          have hkS_lt_self : bundleCostFor c' kS r b < bundleCost c' kS b := by
            apply Classical.byContradiction
            intro hnot
            apply hkS_nEF
            have hle_self : bundleCost c' kS b ≤ bundleCostFor c' kS r b := Rat.not_lt.mp hnot
            intro j'
            by_cases hj'k : j' = kS
            · rw [hj'k]; exact Rat.le_refl
            · by_cases hj'r : j' = r
              · rw [hj'r]; exact hle_self
              · have hj'j : j' = jS := fin3_third kS r jS j' hkS_ne_r hjS_ne_kS.symm hjS_ne_r.symm hj'k hj'r
                rw [hj'j]; exact Rat.le_trans hle_self hkS_pref_r
          have hex_cyc : ∃ idx : Fin 6, perm3Fun idx r = jS ∧ perm3Fun idx jS = kS ∧ perm3Fun idx kS = r := by
            rcases fin3_eq r with rfl | rfl | rfl <;>
            rcases fin3_eq jS with rfl | rfl | rfl <;>
            rcases fin3_eq kS with rfl | rfl | rfl <;>
            first
              | exact absurd rfl hjS_ne_r.symm
              | exact absurd rfl hkS_ne_r.symm
              | exact absurd rfl hjS_ne_kS
              | exact ⟨4, rfl, rfl, rfl⟩
              | exact ⟨5, rfl, rfl, rfl⟩
          rcases hex_cyc with ⟨idx, hfr, hfj, hfk⟩
          refine ⟨extendAlloc gStar (permuteBundles b (perm3Inv idx)) (perm3Inv idx r), ?_⟩
          apply isEFX_extend_with_perm hc gStar hb (perm3Fun idx) (perm3Inv idx)
            (perm3_left_inv idx) (perm3_right_inv idx) r
          intro i
          by_cases hir : i = r
          · rw [hir, hfr]
            right; left
            refine ⟨hjS_ne_r.symm, hr_bound⟩
          · by_cases hij : i = jS
            · rw [hij, hfj]
              right; left
              refine ⟨hkS_ne_r.symm, ?_⟩
              intro j'
              apply rat_le_add_of_nonneg_right'
              · by_cases hj'k : j' = kS
                · rw [hj'k]; exact Rat.le_refl
                · by_cases hj'r : j' = r
                  · rw [hj'r]; exact Rat.le_of_lt hjS_lt_r
                  · have hj'j : j' = jS := fin3_third kS r jS j' hkS_ne_r hjS_ne_kS.symm hjS_ne_r.symm hj'k hj'r
                    rw [hj'j]; exact Rat.le_of_lt hjS_lt_self
              · split
                · exact hc jS gStar
                · exact Rat.le_refl
            · have hik : i = kS := fin3_third r jS kS i hjS_ne_r.symm hkS_ne_r.symm hjS_ne_kS hir hij
              rw [hik, hfk]
              right; right
              refine ⟨rfl, hkS_cheap, ?_⟩
              intro j'
              by_cases hj'r : j' = r
              · rw [hj'r]; exact Rat.le_refl
              · by_cases hj'j : j' = jS
                · rw [hj'j]; exact hkS_pref_r
                · have hj'k : j' = kS := fin3_third r jS kS j' hjS_ne_r.symm hkS_ne_r.symm hjS_ne_kS hj'r hj'j
                  rw [hj'k]; exact Rat.le_of_lt hkS_lt_self
where
  rat_le_add_of_nonneg_right' {a b d : Rat} (hab : a ≤ b) (hd : 0 ≤ d) : a ≤ b + d :=
    Rat.le_trans hab (rat_le_add_of_nonneg_right hd)

-- ============================================================================
-- 4. Canonical Reduction (`CanonicalAlt`) and Sorting Bijection
-- ============================================================================

def LexLeCol {m : Nat} (c : Fin 3 → Fin m → Rat) (g1 g2 : Fin m) : Prop :=
  c 0 g1 < c 0 g2 ∨
  (c 0 g1 = c 0 g2 ∧ c 1 g1 < c 1 g2) ∨
  (c 0 g1 = c 0 g2 ∧ c 1 g1 = c 1 g2 ∧ c 2 g1 ≤ c 2 g2)

def LexGeCol {m : Nat} (c : Fin 3 → Fin m → Rat) (g1 g2 : Fin m) : Prop :=
  LexLeCol c g2 g1

def decLexLeCol {m : Nat} (c : Fin 3 → Fin m → Rat) (g1 g2 : Fin m) : Bool :=
  decide (c 0 g1 < c 0 g2) ||
  (decide (c 0 g1 = c 0 g2) && decide (c 1 g1 < c 1 g2)) ||
  (decide (c 0 g1 = c 0 g2) && decide (c 1 g1 = c 1 g2) && decide (c 2 g1 ≤ c 2 g2))

theorem rat_lt_or_le (a b : Rat) : a < b ∨ b ≤ a := by
  by_cases h : a < b
  · exact Or.inl h
  · exact Or.inr (Rat.not_lt.mp h)

theorem decLexLeCol_iff {m : Nat} (c : Fin 3 → Fin m → Rat) (g1 g2 : Fin m) :
    decLexLeCol c g1 g2 = true ↔ LexLeCol c g1 g2 := by
  unfold decLexLeCol LexLeCol
  simp [Bool.or_eq_true, Bool.and_eq_true, and_assoc, or_assoc]

theorem decLexLeCol_total {m : Nat} (c : Fin 3 → Fin m → Rat) (g1 g2 : Fin m) :
    decLexLeCol c g1 g2 = true ∨ decLexLeCol c g2 g1 = true := by
  rw [decLexLeCol_iff, decLexLeCol_iff]
  unfold LexLeCol
  rcases rat_lt_or_le (c 0 g1) (c 0 g2) with h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases rat_lt_or_le (c 0 g2) (c 0 g1) with h0' | h0'
    · exact Or.inr (Or.inl h0')
    · have e0 : c 0 g1 = c 0 g2 := Rat.le_antisymm h0' h0
      rcases rat_lt_or_le (c 1 g1) (c 1 g2) with h1 | h1
      · exact Or.inl (Or.inr (Or.inl ⟨e0, h1⟩))
      · rcases rat_lt_or_le (c 1 g2) (c 1 g1) with h1' | h1'
        · exact Or.inr (Or.inr (Or.inl ⟨e0.symm, h1'⟩))
        · have e1 : c 1 g1 = c 1 g2 := Rat.le_antisymm h1' h1
          rcases rat_lt_or_le (c 2 g1) (c 2 g2) with h2 | h2
          · exact Or.inl (Or.inr (Or.inr ⟨e0, e1, Rat.le_of_lt h2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨e0.symm, e1.symm, h2⟩))

theorem lexLeCol_trans {m : Nat} {c : Fin 3 → Fin m → Rat} {a b d : Fin m}
    (hab : LexLeCol c a b) (hbd : LexLeCol c b d) : LexLeCol c a d := by
  rcases hab with h0 | ⟨e0, h1⟩ | ⟨e0, e1, h2⟩ <;>
  rcases hbd with h0' | ⟨e0', h1'⟩ | ⟨e0', e1', h2'⟩
  · exact Or.inl (rat_lt_trans h0 h0')
  · exact Or.inl (e0' ▸ h0)
  · exact Or.inl (e0' ▸ h0)
  · exact Or.inl (e0 ▸ h0')
  · refine Or.inr (Or.inl ⟨e0.trans e0', rat_lt_trans h1 h1'⟩)
  · refine Or.inr (Or.inl ⟨e0.trans e0', e1' ▸ h1⟩)
  · exact Or.inl (e0 ▸ h0')
  · refine Or.inr (Or.inl ⟨e0.trans e0', e1 ▸ h1'⟩)
  · refine Or.inr (Or.inr ⟨e0.trans e0', e1.trans e1', Rat.le_trans h2 h2'⟩)

def removeOne {α : Type} [BEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x == a then xs else x :: removeOne a xs

theorem mem_removeOne_of_ne {α : Type} [BEq α] [LawfulBEq α] (a x : α) :
    ∀ l : List α, x ∈ l → x ≠ a → x ∈ removeOne a l
  | [], hx, _ => hx
  | y :: ys, hx, hne => by
    unfold removeOne
    by_cases hya : y == a
    · have hyeq : y = a := beq_iff_eq.mp hya
      simp only [hya, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl (hyeq ▸ hne)
      · exact hmem
    · simp only [hya, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_removeOne_of_ne a x ys hmem hne)

theorem mem_of_mem_removeOne {α : Type} [BEq α] [LawfulBEq α] (a x : α) :
    ∀ l : List α, x ∈ removeOne a l → x ∈ l
  | [], hx => hx
  | y :: ys, hx => by
    unfold removeOne at hx
    split at hx
    · exact List.mem_cons_of_mem y hx
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_of_mem_removeOne a x ys hmem)

theorem nodup_removeOne {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : List α, l.Nodup → (removeOne a l).Nodup
  | [], h => h
  | y :: ys, h => by
    unfold removeOne
    rcases List.nodup_cons.mp h with ⟨hy, hys⟩
    split
    · exact hys
    · apply List.nodup_cons.mpr
      refine ⟨fun hmem => hy (mem_of_mem_removeOne a y ys hmem), nodup_removeOne a ys hys⟩

theorem not_mem_removeOne_self {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : List α, l.Nodup → a ∉ removeOne a l
  | [], _ => by simp [removeOne]
  | y :: ys, h => by
    unfold removeOne
    rcases List.nodup_cons.mp h with ⟨hy, hys⟩
    by_cases hya : y == a
    · simp only [hya, ↓reduceIte]
      have hyeq : y = a := beq_iff_eq.mp hya
      exact hyeq ▸ hy
    · simp only [hya, Bool.false_eq_true, ↓reduceIte]
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hya (beq_iff_eq.mpr rfl)
      · exact not_mem_removeOne_self a ys hys htail

theorem length_removeOne {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : List α, a ∈ l → (removeOne a l).length + 1 = l.length
  | [], ha => False.elim (List.not_mem_nil ha)
  | y :: ys, ha => by
    unfold removeOne
    by_cases hya : y == a
    · simp [hya]
    · simp only [hya, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ha_ys : a ∈ ys := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd (beq_iff_eq.mpr rfl) hya
        · exact hmem
      rw [length_removeOne a ys ha_ys]

def insertByLex {m : Nat} (c : Fin 3 → Fin m → Rat) (x : Fin m) : List (Fin m) → List (Fin m)
  | [] => [x]
  | y :: ys => if decLexLeCol c y x then x :: y :: ys else y :: insertByLex c x ys

def sortDescByLex {m : Nat} (c : Fin 3 → Fin m → Rat) : List (Fin m) → List (Fin m)
  | [] => []
  | x :: xs => insertByLex c x (sortDescByLex c xs)

theorem length_insertByLex {m : Nat} (c : Fin 3 → Fin m → Rat) (x : Fin m) :
    ∀ l : List (Fin m), (insertByLex c x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insertByLex
    split <;> simp [length_insertByLex]

theorem mem_insertByLex {m : Nat} (c : Fin 3 → Fin m → Rat) (x z : Fin m) :
    ∀ l : List (Fin m), z ∈ insertByLex c x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertByLex]
  | y :: ys => by
    unfold insertByLex
    split
    · simp [List.mem_cons]
    · simp [List.mem_cons, mem_insertByLex, or_left_comm]

theorem nodup_insertByLex {m : Nat} (c : Fin 3 → Fin m → Rat) (x : Fin m) :
    ∀ l : List (Fin m), x ∉ l → l.Nodup → (insertByLex c x l).Nodup
  | [], _, _ => by simp [insertByLex]
  | y :: ys, hx, hl => by
    unfold insertByLex
    rcases List.nodup_cons.mp hl with ⟨hy, hys⟩
    split
    · apply List.nodup_cons.mpr; exact ⟨hx, hl⟩
    · apply List.nodup_cons.mpr
      refine ⟨fun hmem => ?_, nodup_insertByLex c x ys (fun h => hx (List.mem_cons_of_mem y h)) hys⟩
      rw [mem_insertByLex] at hmem
      rcases hmem with rfl | hy_ys
      · exact hx List.mem_cons_self
      · exact hy hy_ys

theorem length_sortDescByLex {m : Nat} (c : Fin 3 → Fin m → Rat) :
    ∀ l : List (Fin m), (sortDescByLex c l).length = l.length
  | [] => rfl
  | x :: xs => by
    unfold sortDescByLex
    rw [length_insertByLex, length_sortDescByLex]
    simp

theorem mem_sortDescByLex {m : Nat} (c : Fin 3 → Fin m → Rat) (z : Fin m) :
    ∀ l : List (Fin m), z ∈ sortDescByLex c l ↔ z ∈ l
  | [] => by simp [sortDescByLex]
  | x :: xs => by
    unfold sortDescByLex
    rw [mem_insertByLex, mem_sortDescByLex]
    simp [List.mem_cons]

theorem nodup_sortDescByLex {m : Nat} (c : Fin 3 → Fin m → Rat) :
    ∀ l : List (Fin m), l.Nodup → (sortDescByLex c l).Nodup
  | [], h => h
  | x :: xs, h => by
    unfold sortDescByLex
    rcases List.nodup_cons.mp h with ⟨hx, hxs⟩
    apply nodup_insertByLex
    · rwa [mem_sortDescByLex]
    · exact nodup_sortDescByLex c xs hxs

def AllPairsDesc {m : Nat} (c : Fin 3 → Fin m → Rat) : List (Fin m) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, LexGeCol c x y) ∧ AllPairsDesc c xs

theorem allPairsDesc_insertByLex {m : Nat} (c : Fin 3 → Fin m → Rat) (x : Fin m) :
    ∀ l : List (Fin m), AllPairsDesc c l → AllPairsDesc c (insertByLex c x l)
  | [], _ => ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  | y :: ys, ⟨hy, hys⟩ => by
    unfold insertByLex
    by_cases hle : decLexLeCol c y x = true
    · simp only [hle]
      have hxy : LexGeCol c x y := (decLexLeCol_iff c y x).mp hle
      refine ⟨?_, ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hxy
      · exact lexLeCol_trans (hy z hzys) hxy
    · simp only [hle]
      have hyx : LexGeCol c y x := by
        have htot := decLexLeCol_total c y x
        rcases htot with h | h
        · exact absurd h hle
        · exact (decLexLeCol_iff c x y).mp h
      refine ⟨?_, allPairsDesc_insertByLex c x ys hys⟩
      intro z hz
      rw [mem_insertByLex] at hz
      rcases hz with rfl | hzys
      · exact hyx
      · exact hy z hzys

theorem allPairsDesc_sortDescByLex {m : Nat} (c : Fin 3 → Fin m → Rat) :
    ∀ l : List (Fin m), AllPairsDesc c (sortDescByLex c l)
  | [] => trivial
  | x :: xs => by
    unfold sortDescByLex
    exact allPairsDesc_insertByLex c x (sortDescByLex c xs) (allPairsDesc_sortDescByLex c xs)

theorem allPairsDesc_adj {m : Nat} {c : Fin 3 → Fin m → Rat} :
    ∀ (l : List (Fin m)), AllPairsDesc c l →
      ∀ (k : Nat) (hk : k + 1 < l.length),
        LexGeCol c (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk)
  | [], _, k, hk => by simp at hk
  | [x], _, k, hk => by simp at hk
  | x :: y :: ys, ⟨hx, hrest⟩, 0, _ => hx y List.mem_cons_self
  | x :: y :: ys, ⟨_, hrest⟩, k + 1, hk => by
    exact allPairsDesc_adj (y :: ys) hrest k (Nat.lt_of_succ_lt_succ hk)

def idxOf {α : Type} [BEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else idxOf x ys + 1

theorem idxOf_lt_length {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ l : List α, x ∈ l → idxOf x l < l.length
  | [], hx => False.elim (List.not_mem_nil hx)
  | y :: ys, hx => by
    unfold idxOf
    by_cases hxy : x == y
    · simp [hxy]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd (beq_iff_eq.mpr rfl) hxy
        · exact hmem
      exact Nat.succ_lt_succ (idxOf_lt_length x ys hx')

theorem getElem_idxOf {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α) (hx : x ∈ l), l[idxOf x l]'(idxOf_lt_length x l hx) = x
  | [], hx => False.elim (List.not_mem_nil hx)
  | y :: ys, hx => by
    by_cases hxy : x == y
    · have hxeq : x = y := beq_iff_eq.mp hxy
      simp [idxOf, hxeq]
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd (beq_iff_eq.mpr rfl) hxy
        · exact hmem
      have hi : idxOf x (y :: ys) = idxOf x ys + 1 := by simp [idxOf, hxy]
      simp only [hi, List.getElem_cons_succ]
      exact getElem_idxOf x ys hx'

theorem idxOf_getElem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Nat) (hi : i < l.length), idxOf (l[i]'hi) l = i
  | [], _, i, hi => by simp at hi
  | y :: ys, hl, 0, _ => by simp [idxOf]
  | y :: ys, hl, i + 1, hi => by
    rcases List.nodup_cons.mp hl with ⟨hy, hys⟩
    have hi' : i < ys.length := Nat.lt_of_succ_lt_succ hi
    have hmem : ys[i]'hi' ∈ ys := List.getElem_mem hi'
    have hne : (ys[i]'hi' == y) = false := by
      apply Bool.eq_false_iff.mpr
      intro hbeq
      have heq : ys[i]'hi' = y := beq_iff_eq.mp hbeq
      exact hy (heq ▸ hmem)
    simp only [List.getElem_cons_succ, idxOf, hne, Bool.false_eq_true, ↓reduceIte]
    exact congrArg Nat.succ (idxOf_getElem ys hys i hi')

structure CanonicalAlt (m : Nat) (c : Fin 3 → Fin m → Rat) : Prop where
  nonneg : NonnegInstance m c
  pos_sum : ∀ i : Fin 3, 0 < ratSum m (c i)
  sum_eq_one : ∀ i : Fin 3, ratSum m (c i) = 1
  diag_min : ∀ i : Fin 3, ∀ hi : i.val < m, ∀ g : Fin m, c i ⟨i.val, hi⟩ ≤ c i g
  disjoint : ∀ p q : Fin 3, p ≠ q → ∀ g : Fin m, ∀ hp : p.val < m, ∀ hq : q.val < m,
    c p ⟨p.val, hp⟩ < c p g ∨ c q ⟨q.val, hq⟩ < c q g
  diag_sort : (h0 : 0 < m) → (h1 : 1 < m) → (h2 : 2 < m) →
    c 0 ⟨0, h0⟩ ≤ c 1 ⟨1, h1⟩ ∧ c 1 ⟨1, h1⟩ ≤ c 2 ⟨2, h2⟩
  lex_tail : ∀ k : Nat, (hk1 : 3 ≤ k) → (hk2 : k + 1 < m) →
    LexGeCol c ⟨k, Nat.lt_of_succ_lt hk2⟩ ⟨k + 1, hk2⟩

/-- **Main Reduction Theorem (for `m = k + 1` with `3 ≤ m`)**:
If every `(3, k)` instance has an EFX allocation and every `(3, k + 1)` instance satisfying
`CanonicalAlt (k + 1)` has an EFX allocation, then EVERY nonnegative `(3, k + 1)` instance has an EFX allocation. -/
theorem efx_of_canonical_alt {k : Nat} (hk : 2 ≤ k) (h_prev : AllEFX k)
    (h_canon : ∀ c' : Fin 3 → Fin (k + 1) → Rat, CanonicalAlt (k + 1) c' → ∃ a, IsEFX c' a) :
    AllEFX (k + 1) := by
  let m := k + 1
  have hm3 : 3 ≤ m := Nat.succ_le_succ hk
  have h0m : 0 < m := Nat.lt_of_lt_of_le (by decide) hm3
  have h1m : 1 < m := Nat.lt_of_lt_of_le (by decide) hm3
  have h2m : 2 < m := Nat.lt_of_lt_of_le (by decide) hm3
  intro c hc
  -- Step 1: If any row sums to 0, its entries are all 0 and `efx_of_zero_row` applies.
  by_cases hzero : ∃ i0 : Fin 3, ratSum m (c i0) = 0
  · rcases hzero with ⟨i0, hi0⟩
    have hrow : ∀ g : Fin m, c i0 g = 0 := ratSum_eq_zero_of_nonneg (hc i0) hi0
    exact ⟨fun _ => i0, efx_of_zero_row hc i0 hrow⟩
  · -- Normalize each row by `1 / ratSum m (c i)` so every row sums to 1.
    have hpos_orig : ∀ i : Fin 3, 0 < ratSum m (c i) := by
      intro i
      have hge := ratSum_nonneg (hc i)
      have hne : ratSum m (c i) ≠ 0 := fun h => hzero ⟨i, h⟩
      rcases rat_lt_or_le 0 (ratSum m (c i)) with hlt | hle
      · exact hlt
      · exact absurd (Rat.le_antisymm hle hge) hne
    let scale : Fin 3 → Rat := fun i => (ratSum m (c i))⁻¹
    have hscale_pos : ∀ i : Fin 3, 0 < scale i := by
      intro i
      apply Classical.byContradiction
      intro hnot
      have hle := Rat.not_lt.mp hnot
      have hmul := rat_mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (hpos_orig i))
      rw [Rat.inv_mul_cancel (ratSum m (c i)) (fun heq => Rat.lt_irrefl (heq ▸ hpos_orig i)), Rat.zero_mul] at hmul
      exact absurd hmul (by decide)
    let c1 : Fin 3 → Fin m → Rat := fun i g => scale i * c i g
    have hc1_nonneg : NonnegInstance m c1 := fun i g =>
      Rat.le_trans (by rw [Rat.zero_mul]; exact Rat.le_refl)
        (rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (hscale_pos i)) (hc i g))
    have hc1_sum : ∀ i : Fin 3, ratSum m (c1 i) = 1 := by
      intro i
      dsimp [c1]
      rw [ratSum_scale_left]
      have := Rat.mul_inv_cancel (ratSum m (c i)) (fun heq => Rat.lt_irrefl (heq ▸ hpos_orig i))
      rwa [Rat.mul_comm] at this
    suffices h1 : ∃ a : Fin m → Fin 3, IsEFX c1 a by
      rcases h1 with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have heq_c : c = fun u g' => ratSum m (c u) * c1 u g' := by
        funext u g'
        dsimp [c1, scale]
        rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (fun heq => Rat.lt_irrefl (heq ▸ hpos_orig u)), Rat.one_mul]
      rw [heq_c]
      exact isEFX_scale_inv (fun u => ratSum m (c u)) hpos_orig ha
    -- Step 2: Find a cheapest chore `gmin i` for each agent `i` under `c1`.
    have hex_min : ∀ i : Fin 3, ∃ g0 : Fin m, ∀ g : Fin m, c1 i g0 ≤ c1 i g := by
      intro i
      have hne : ∃ g : Fin m, g ∈ List.finRange m ∧ True := ⟨⟨0, h0m⟩, List.mem_finRange _, trivial⟩
      rcases exists_min_over_list (List.finRange m) (fun _ => True) (c1 i) hne with ⟨g0, _, _, hg0⟩
      exact ⟨g0, fun g => hg0 g (List.mem_finRange g) trivial⟩
    rcases hex_min 0 with ⟨g0, hg0⟩
    rcases hex_min 1 with ⟨g1, hg1⟩
    rcases hex_min 2 with ⟨g2, hg2⟩
    let gmin : Fin 3 → Fin m := fun i => match i.val with | 0 => g0 | 1 => g1 | _ => g2
    have hgmin : ∀ i : Fin 3, ∀ g : Fin m, c1 i (gmin i) ≤ c1 i g := by
      intro i g
      rcases fin3_eq i with rfl | rfl | rfl
      · exact hg0 g
      · exact hg1 g
      · exact hg2 g
    -- Step 3: If two distinct agents share ANY cheapest chore, apply `efx_insertion_shared_cheapest`.
    by_cases hshared : ∃ p q : Fin 3, p ≠ q ∧ ∃ gS : Fin m,
        (∀ g : Fin m, c1 p gS ≤ c1 p g) ∧ (∀ g : Fin m, c1 q gS ≤ c1 q g)
    · rcases hshared with ⟨p, q, hpq, gS, hp, hq⟩
      exact efx_insertion_shared_cheapest h_prev hc1_nonneg p q hpq gS hp hq
    · -- Otherwise, `gmin 0, gmin 1, gmin 2` are pairwise distinct and have strictly disjoint argmins.
      have h_disj : ∀ p q : Fin 3, p ≠ q → ∀ g : Fin m,
          c1 p (gmin p) < c1 p g ∨ c1 q (gmin q) < c1 q g := by
        intro p q hpq g
        apply Classical.byContradiction
        intro hnot
        have hnp : ¬ (c1 p (gmin p) < c1 p g) := fun h => hnot (Or.inl h)
        have hnq : ¬ (c1 q (gmin q) < c1 q g) := fun h => hnot (Or.inr h)
        have hgp : ∀ g' : Fin m, c1 p g ≤ c1 p g' := fun g' => Rat.le_trans (Rat.not_lt.mp hnp) (hgmin p g')
        have hgq : ∀ g' : Fin m, c1 q g ≤ c1 q g' := fun g' => Rat.le_trans (Rat.not_lt.mp hnq) (hgmin q g')
        exact hshared ⟨p, q, hpq, g, hgp, hgq⟩
      have h_gmin_ne : ∀ p q : Fin 3, p ≠ q → gmin p ≠ gmin q := by
        intro p q hpq heq
        rcases h_disj p q hpq (gmin p) with hlt | hlt
        · exact Rat.lt_irrefl hlt
        · rw [heq] at hlt; exact Rat.lt_irrefl hlt
      -- Step 4: Sort the 3 agents by `c1 i (gmin i)` ascending using `perm3Fun idx`.
      let v : Fin 3 → Rat := fun i => c1 i (gmin i)
      have hex_sort_agents : ∃ idx : Fin 6,
          v (perm3Fun idx 0) ≤ v (perm3Fun idx 1) ∧ v (perm3Fun idx 1) ≤ v (perm3Fun idx 2) := by
        rcases rat_lt_or_le (v 0) (v 1) with h01 | h10
        · rcases rat_lt_or_le (v 1) (v 2) with h12 | h21
          · exact ⟨0, Rat.le_of_lt h01, Rat.le_of_lt h12⟩
          · rcases rat_lt_or_le (v 0) (v 2) with h02 | h20
            · exact ⟨3, Rat.le_of_lt h02, h21⟩
            · first
                | exact ⟨4, h20, Rat.le_of_lt h01⟩
                | exact ⟨5, h20, Rat.le_of_lt h01⟩
        · rcases rat_lt_or_le (v 0) (v 2) with h02 | h20
          · exact ⟨1, h10, Rat.le_of_lt h02⟩
          · rcases rat_lt_or_le (v 1) (v 2) with h12 | h21
            · first
                | exact ⟨4, Rat.le_of_lt h12, h20⟩
                | exact ⟨5, Rat.le_of_lt h12, h20⟩
            · exact ⟨2, h21, h10⟩
      rcases hex_sort_agents with ⟨idx, h_v01, h_v12⟩
      let π := perm3Fun idx
      let πInv := perm3Inv idx
      have hπL : ∀ x, πInv (π x) = x := perm3_left_inv idx
      have hπR : ∀ y, π (πInv y) = y := perm3_right_inv idx
      let c2 : Fin 3 → Fin m → Rat := fun i g => c1 (π i) g
      suffices h2 : ∃ a : Fin m → Fin 3, IsEFX c2 a by
        rcases h2 with ⟨a2, ha2⟩
        have heq_c1 : (fun i g => c2 (πInv i) g) = c1 := by
          funext i g; dsimp [c2]; rw [hπR]
        have hefx := isEFX_perm_agents πInv π hπR hπL ha2
        rw [heq_c1] at hefx
        exact ⟨fun g => π (a2 g), hefx⟩
      let gmin2 : Fin 3 → Fin m := fun i => gmin (π i)
      have hc2_nonneg : NonnegInstance m c2 := fun i g => hc1_nonneg (π i) g
      have hc2_sum : ∀ i : Fin 3, ratSum m (c2 i) = 1 := fun i => hc1_sum (π i)
      have hc2_min : ∀ i : Fin 3, ∀ g : Fin m, c2 i (gmin2 i) ≤ c2 i g := fun i g => hgmin (π i) g
      have hc2_disj : ∀ p q : Fin 3, p ≠ q → ∀ g : Fin m,
          c2 p (gmin2 p) < c2 p g ∨ c2 q (gmin2 q) < c2 q g := by
        intro p q hpq g
        have hπ_ne : π p ≠ π q := fun h => hpq (by have := congrArg πInv h; rwa [hπL, hπL] at this)
        exact h_disj (π p) (π q) hπ_ne g
      have hc2_g01 : gmin2 0 ≠ gmin2 1 :=
        h_gmin_ne (π 0) (π 1) (fun h => absurd (by have := congrArg πInv h; rwa [hπL, hπL] at this) (by decide))
      have hc2_g02 : gmin2 0 ≠ gmin2 2 :=
        h_gmin_ne (π 0) (π 2) (fun h => absurd (by have := congrArg πInv h; rwa [hπL, hπL] at this) (by decide))
      have hc2_g12 : gmin2 1 ≠ gmin2 2 :=
        h_gmin_ne (π 1) (π 2) (fun h => absurd (by have := congrArg πInv h; rwa [hπL, hπL] at this) (by decide))
      -- Step 5: Build the chore permutation placing `gmin2 0, gmin2 1, gmin2 2` at `0, 1, 2`
      -- and sorting the remaining chores `3..m-1` lexicographically descending (`sortDescByLex c2`).
      let r0 := removeOne (gmin2 0) (List.finRange m)
      let r1 := removeOne (gmin2 1) r0
      let r2 := removeOne (gmin2 2) r1
      have h_nodup_fr : (List.finRange m).Nodup := List.nodup_finRange m
      have hg0_fr : gmin2 0 ∈ List.finRange m := List.mem_finRange _
      have hg1_r0 : gmin2 1 ∈ r0 := mem_removeOne_of_ne _ _ _ (List.mem_finRange _) hc2_g01.symm
      have hg2_r1 : gmin2 2 ∈ r1 :=
        mem_removeOne_of_ne _ _ _ (mem_removeOne_of_ne _ _ _ (List.mem_finRange _) hc2_g02.symm) hc2_g12.symm
      have h_nodup_r0 : r0.Nodup := nodup_removeOne _ _ h_nodup_fr
      have h_nodup_r1 : r1.Nodup := nodup_removeOne _ _ h_nodup_r0
      have h_nodup_r2 : r2.Nodup := nodup_removeOne _ _ h_nodup_r1
      have h_len_r2 : r2.length + 3 = m := by
        have hlen_fr : (List.finRange m).length = m := List.length_finRange
        have h0 := length_removeOne (gmin2 0) (List.finRange m) hg0_fr
        have h1 := length_removeOne (gmin2 1) r0 hg1_r0
        have h2 := length_removeOne (gmin2 2) r1 hg2_r1
        change r0.length + 1 = (List.finRange m).length at h0
        change r1.length + 1 = r0.length at h1
        change r2.length + 1 = r1.length at h2
        omega
      let tail := sortDescByLex c2 r2
      let allList : List (Fin m) := [gmin2 0, gmin2 1, gmin2 2] ++ tail
      have h_len_tail : tail.length = r2.length := length_sortDescByLex c2 r2
      have h_len_all : allList.length = m := by
        simp only [allList, List.length_cons, List.length_append, List.length_nil, h_len_tail]
        omega
      have h_nodup_tail : tail.Nodup := nodup_sortDescByLex c2 r2 h_nodup_r2
      have h_not_g0_tail : gmin2 0 ∉ tail := by
        rw [mem_sortDescByLex]
        intro h
        exact not_mem_removeOne_self (gmin2 0) (List.finRange m) h_nodup_fr
          (mem_of_mem_removeOne _ _ _ (mem_of_mem_removeOne _ _ _ h))
      have h_not_g1_tail : gmin2 1 ∉ tail := by
        rw [mem_sortDescByLex]
        intro h
        exact not_mem_removeOne_self (gmin2 1) r0 h_nodup_r0 (mem_of_mem_removeOne _ _ _ h)
      have h_not_g2_tail : gmin2 2 ∉ tail := by
        rw [mem_sortDescByLex]
        exact not_mem_removeOne_self (gmin2 2) r1 h_nodup_r1
      have h_nodup_all : allList.Nodup := by
        dsimp [allList]
        apply List.nodup_cons.mpr
        refine ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨h_not_g2_tail, h_nodup_tail⟩⟩⟩
        · simp only [List.mem_cons] at h
          rcases h with heq | heq | hm
          · exact hc2_g01 heq
          · exact hc2_g02 heq
          · exact h_not_g0_tail hm
        · simp only [List.mem_cons] at h
          rcases h with heq | hm
          · exact hc2_g12 heq
          · exact h_not_g1_tail hm
      have h_mem_all : ∀ g : Fin m, g ∈ allList := by
        intro g
        dsimp [allList]
        by_cases hg0' : g = gmin2 0
        · simp [hg0']
        · by_cases hg1' : g = gmin2 1
          · simp [hg1']
          · by_cases hg2' : g = gmin2 2
            · simp [hg2']
            · simp only [List.mem_cons]
              right; right; right
              rw [mem_sortDescByLex]
              exact mem_removeOne_of_ne _ _ _
                (mem_removeOne_of_ne _ _ _
                  (mem_removeOne_of_ne _ _ _ (List.mem_finRange g) hg0') hg1') hg2'
      let σ : Fin m → Fin m := fun x => allList[x.val]'(by have := x.isLt; omega)
      let σInv : Fin m → Fin m := fun g => ⟨idxOf g allList, by have := idxOf_lt_length g allList (h_mem_all g); omega⟩
      have hσL : ∀ x, σInv (σ x) = x := by
        intro x
        apply Fin.ext
        exact idxOf_getElem allList h_nodup_all x.val (by have := x.isLt; omega)
      have hσR : ∀ g, σ (σInv g) = g := by
        intro g
        exact getElem_idxOf g allList (h_mem_all g)
      let c3 : Fin 3 → Fin m → Rat := fun i x => c2 i (σ x)
      have h_σ0 : σ ⟨0, h0m⟩ = gmin2 0 := rfl
      have h_σ1 : σ ⟨1, h1m⟩ = gmin2 1 := rfl
      have h_σ2 : σ ⟨2, h2m⟩ = gmin2 2 := rfl
      have h_σ_diag : ∀ (i : Fin 3) (hi : i.val < m), σ ⟨i.val, hi⟩ = gmin2 i := by
        intro i hi
        rcases fin3_eq i with rfl | rfl | rfl <;> rfl
      have h_canon3 : CanonicalAlt m c3 :=
        { nonneg := fun i x => hc2_nonneg i (σ x)
          pos_sum := by
            intro i
            have hsum : ratSum m (c3 i) = 1 := by
              dsimp [c3]
              rw [ratSum_perm (c2 i) σ σInv hσL hσR]
              exact hc2_sum i
            rw [hsum]; decide
          sum_eq_one := by
            intro i
            dsimp [c3]
            rw [ratSum_perm (c2 i) σ σInv hσL hσR]
            exact hc2_sum i
          diag_min := by
            intro i hi x
            dsimp [c3]
            rw [h_σ_diag i hi]
            exact hc2_min i (σ x)
          disjoint := by
            intro p q hpq x hp hq
            dsimp [c3]
            rw [h_σ_diag p hp, h_σ_diag q hq]
            exact hc2_disj p q hpq (σ x)
          diag_sort := by
            intro h0' h1' h2'
            dsimp [c3]
            have hs0 : σ 0 = gmin2 0 := rfl
            have hs1 : σ ⟨1, h1'⟩ = gmin2 1 := rfl
            have hs2 : σ ⟨2, h2'⟩ = gmin2 2 := rfl
            rw [hs0, hs1, hs2]
            exact ⟨h_v01, h_v12⟩
          lex_tail := by
            intro idxk hk1 hk2
            have h_all_tail : ∀ t (ht : t < tail.length),
                allList[t + 3]'(by simp only [allList, List.length_cons, List.length_append, List.length_nil]; omega) =
                  tail[t]'ht := fun t ht => rfl
            have hidx_len : (idxk - 3) + 1 < tail.length := by
              rw [h_len_tail]; omega
            have hadj := allPairsDesc_adj tail (allPairsDesc_sortDescByLex c2 r2) (idxk - 3) hidx_len
            have hidx_eq1 : (idxk - 3) + 3 = idxk := by omega
            have hidx_eq2 : ((idxk - 3) + 1) + 3 = idxk + 1 := by omega
            have hσA : σ ⟨idxk, Nat.lt_of_succ_lt hk2⟩ = tail[idxk - 3]'(Nat.lt_of_succ_lt hidx_len) := by
              dsimp [σ]
              have heq := h_all_tail (idxk - 3) (Nat.lt_of_succ_lt hidx_len)
              simp only [hidx_eq1] at heq
              exact heq
            have hσB : σ ⟨idxk + 1, hk2⟩ = tail[(idxk - 3) + 1]'hidx_len := by
              dsimp [σ]
              have heq := h_all_tail ((idxk - 3) + 1) hidx_len
              simp only [hidx_eq2] at heq
              exact heq
            unfold LexGeCol LexLeCol c3
            rw [hσA, hσB]
            exact hadj }
      rcases h_canon c3 h_canon3 with ⟨a3, ha3⟩
      have heq_c2 : (fun i g => c3 i (σInv g)) = c2 := by
        funext i g; dsimp [c3]; rw [hσR]
      have hefx := isEFX_perm_chores σInv σ hσR hσL ha3
      rw [heq_c2] at hefx
      exact ⟨fun g => a3 (σInv g), hefx⟩

end EFX
