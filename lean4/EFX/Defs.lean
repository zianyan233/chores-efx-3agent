/-!
# Basic Definitions, Rat Helpers, Finite Sums, and Invariances for 3-Agent Additive Chores EFX

Pure Lean 4 (`Init` only, zero Mathlib, zero `sorry`).
-/

namespace EFX

-- ============================================================================
-- 1. Basic `Rat` arithmetic and order helpers missing from bare `Init`
-- ============================================================================

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' : a + c ≤ a + d := Rat.add_le_add_left.mpr h2
  have h2' : a + d ≤ b + d := by
    rw [Rat.add_comm a d, Rat.add_comm b d]
    exact Rat.add_le_add_left.mpr h1
  exact Rat.le_trans h1' h2'

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h2 ⊢
  exact ⟨Rat.le_trans h1 h2.1, fun hca => h2.2 (Rat.le_trans hca h1)⟩

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  exact ⟨Rat.le_trans h1.1 h2, fun hca => h1.2 (Rat.le_trans h2 hca)⟩

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

theorem rat_add_lt_add_right {a b c : Rat} (h : a < b) : a + c < b + c := by
  rw [Rat.add_comm a c, Rat.add_comm b c]
  exact Rat.add_lt_add_left.mpr h

theorem rat_add_le_add_right {a b c : Rat} : a + c ≤ b + c ↔ a ≤ b := by
  rw [Rat.add_comm a c, Rat.add_comm b c]
  exact Rat.add_le_add_left

theorem rat_add_lt_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  have h1' : a + c < a + d := Rat.add_lt_add_left.mpr h2
  have h2' : a + d ≤ b + d := rat_add_le_add_right.mpr h1
  exact rat_lt_of_lt_of_le h1' h2'

theorem rat_add_lt_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have h1' : a + c ≤ a + d := Rat.add_le_add_left.mpr h2
  have h2' : a + d < b + d := rat_add_lt_add_right h1
  exact rat_lt_of_le_of_lt h1' h2'

theorem rat_le_add_of_nonneg_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a) |>.mpr hb
  simpa [Rat.add_zero] using h

theorem rat_le_add_of_nonneg_left {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  rw [Rat.add_comm]
  exact rat_le_add_of_nonneg_right ha

theorem rat_lt_add_of_pos_right {a b : Rat} (hb : 0 < b) : a < a + b := by
  have h := Rat.add_lt_add_left (c := a) |>.mpr hb
  simpa [Rat.add_zero] using h

theorem rat_lt_add_of_pos_left {a b : Rat} (ha : 0 < a) : b < a + b := by
  rw [Rat.add_comm]
  exact rat_lt_add_of_pos_right ha

theorem rat_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_eq_add_neg]
  have h : (a + -b) + 0 ≤ (a + -b) + b := Rat.add_le_add_left.mpr hb
  have hneg : -b + b = 0 := by rw [Rat.add_comm]; exact Rat.add_neg_cancel b
  rw [Rat.add_zero, Rat.add_assoc, hneg, Rat.add_zero] at h
  exact h

theorem rat_sub_le_iff_le_add {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := by
  rw [Rat.sub_eq_add_neg]
  constructor
  · intro h
    have h' := rat_add_le_add_right (c := b) |>.mpr h
    have hneg : -b + b = 0 := by rw [Rat.add_comm]; exact Rat.add_neg_cancel b
    rwa [Rat.add_assoc, hneg, Rat.add_zero] at h'
  · intro h
    have h' := rat_add_le_add_right (c := -b) |>.mpr h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h'

theorem rat_lt_sub_iff_add_lt {a b c : Rat} : a < b - c ↔ a + c < b := by
  rw [Rat.sub_eq_add_neg]
  constructor
  · intro h
    have h' := rat_add_lt_add_right (c := c) h
    have hneg : -c + c = 0 := by rw [Rat.add_comm]; exact Rat.add_neg_cancel c
    rwa [Rat.add_assoc, hneg, Rat.add_zero] at h'
  · intro h
    have h' := rat_add_lt_add_right (c := -c) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h'

theorem rat_sub_lt_iff_lt_add {a b c : Rat} : a - b < c ↔ a < c + b := by
  rw [Rat.sub_eq_add_neg]
  constructor
  · intro h
    have h' := rat_add_lt_add_right (c := b) h
    have hneg : -b + b = 0 := by rw [Rat.add_comm]; exact Rat.add_neg_cancel b
    rwa [Rat.add_assoc, hneg, Rat.add_zero] at h'
  · intro h
    have h' := rat_add_lt_add_right (c := -b) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h'

theorem rat_neg_nonpos_of_nonneg {a : Rat} (ha : 0 ≤ a) : -a ≤ 0 := by
  have h := Rat.add_le_add_left (c := -a) |>.mpr ha
  have hneg : -a + a = 0 := by rw [Rat.add_comm]; exact Rat.add_neg_cancel a
  rwa [Rat.add_zero, hneg] at h

theorem rat_add_sub_cancel {a b : Rat} : (a + b) - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

theorem rat_sub_add_cancel {a b : Rat} : (a - b) + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc]
  have hneg : -b + b = 0 := by rw [Rat.add_comm]; exact Rat.add_neg_cancel b
  rw [hneg, Rat.add_zero]

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]
  exact Rat.mul_le_mul_of_nonneg_left h hc

theorem rat_mul_lt_mul_of_pos_right {a b c : Rat} (h : a < b) (hc : 0 < c) :
    a * c < b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]
  exact Rat.mul_lt_mul_of_pos_left h hc

theorem rat_neg_mul {a b : Rat} : -(a * b) = (-a) * b := by
  have h : a * b + (-a) * b = 0 := by
    rw [← Rat.add_mul, Rat.add_neg_cancel, Rat.zero_mul]
  have h2 := congrArg (· + -(a * b)) h
  have hcomm : -(a * b) = -(a * b) := rfl
  rw [Rat.add_comm (a * b), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
  rw [Rat.add_comm 0] at h2
  rw [Rat.add_zero] at h2
  exact h2.symm

-- ============================================================================
-- 2. Finite Sums over `Fin n` and Bijection Invariance
-- ============================================================================

def ratSum : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + ratSum n (fun j => f j.succ)

theorem ratSum_zero_fn (n : Nat) : ratSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ratSum, ih, Rat.add_zero]

theorem ratSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    ratSum n f = ratSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratSum, h (0 : Fin (n + 1))]
    congr 1
    exact ih (fun j => h j.succ)

theorem ratSum_add {n : Nat} (f g : Fin n → Rat) :
    ratSum n (fun i => f i + g i) = ratSum n f + ratSum n g := by
  induction n with
  | zero => simp [ratSum, Rat.add_zero]
  | succ n ih =>
    simp only [ratSum, ih]
    rw [Rat.add_assoc (f 0), ← Rat.add_assoc (g 0), Rat.add_comm (g 0) (ratSum n _),
        Rat.add_assoc (ratSum n _), ← Rat.add_assoc (f 0)]

theorem ratSum_scale_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    ratSum n (fun i => c * f i) = c * ratSum n f := by
  induction n with
  | zero => simp [ratSum, Rat.mul_zero]
  | succ n ih => simp [ratSum, ih, Rat.mul_add]

theorem ratSum_nonneg {n : Nat} {f : Fin n → Rat} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ratSum n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [ratSum]
    have h0 : (0 : Rat) ≤ 0 + 0 := by rw [Rat.add_zero]; exact Rat.le_refl
    exact Rat.le_trans h0 (rat_add_le_add (hf 0) (ih (fun j => hf j.succ)))

theorem ratSum_le_ratSum {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    ratSum n f ≤ ratSum n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [ratSum]
    exact rat_add_le_add (h 0) (ih (fun j => h j.succ))

theorem ratSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → Rat}
    (hf : ∀ i, 0 ≤ f i) (hsum : ratSum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [ratSum] at hsum
    have h0 : 0 ≤ f 0 := hf 0
    have hs : 0 ≤ ratSum n (fun j => f j.succ) := ratSum_nonneg (fun j => hf j.succ)
    have hf0 : f 0 = 0 := by
      apply Rat.le_antisymm _ h0
      have hle := rat_le_add_of_nonneg_right (a := f 0) hs
      rwa [hsum] at hle
    have hrest : ratSum n (fun j => f j.succ) = 0 := by
      rw [hf0] at hsum
      rwa [Rat.add_comm 0, Rat.add_zero] at hsum
    intro i
    cases i using Fin.cases with
    | zero => exact hf0
    | succ j => exact ih (fun k => hf k.succ) hrest j

theorem ratSum_pos_of_mem_pos {n : Nat} {f : Fin n → Rat}
    (hf : ∀ i, 0 ≤ f i) (k : Fin n) (hk : 0 < f k) : 0 < ratSum n f := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [ratSum]
    have hz : (0 : Rat) + 0 = 0 := Rat.add_zero 0
    cases k using Fin.cases with
    | zero =>
      have hlt := rat_add_lt_of_lt_of_le hk (ratSum_nonneg (fun j => hf j.succ))
      rwa [hz] at hlt
    | succ j =>
      have hlt := rat_add_lt_of_le_of_lt (hf 0) (ih (fun x => hf x.succ) j hk)
      rwa [hz] at hlt

/-- Delete index `k` from `Fin (n + 1)`. -/
def skipAt {n : Nat} (k : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < k.val then ⟨j.val, Nat.lt_trans h k.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem skipAt_ne {n : Nat} (k : Fin (n + 1)) (j : Fin n) : skipAt k j ≠ k := by
  simp only [skipAt]
  split
  next h =>
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  next h =>
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega

/-- Inverse of `skipAt k` on `{x : Fin (n + 1) // x ≠ k}`. -/
def unskipAt {n : Nat} (k x : Fin (n + 1)) (hx : x ≠ k) : Fin n :=
  if h : x.val < k.val then ⟨x.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ k.isLt)⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ k.val := fun hv => hx (Fin.ext hv)
    have hxk := x.isLt
    omega⟩

theorem unskipAt_congr {n : Nat} (k x1 x2 : Fin (n + 1)) (hx : x1 = x2)
    (h1 : x1 ≠ k) (h2 : x2 ≠ k) : unskipAt k x1 h1 = unskipAt k x2 h2 := by
  subst hx; rfl

theorem skipAt_unskipAt {n : Nat} (k x : Fin (n + 1)) (hx : x ≠ k) :
    skipAt k (unskipAt k x hx) = x := by
  simp only [skipAt, unskipAt]
  split
  next => simp
  next =>
    have hne : x.val ≠ k.val := fun hv => hx (Fin.ext hv)
    have hnot : ¬ ((⟨x.val - 1, by
      have hxk := x.isLt; omega⟩ : Fin n).val < k.val) := by dsimp; omega
    simp only [hnot, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)

theorem unskipAt_skipAt {n : Nat} (k : Fin (n + 1)) (j : Fin n) :
    unskipAt k (skipAt k j) (skipAt_ne k j) = j := by
  simp only [skipAt, unskipAt]
  split
  next => simp
  next =>
    have hnot : ¬ ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)).val < k.val) := by
      dsimp; omega
    simp [hnot]

theorem skipAt_zero {n : Nat} (j : Fin n) : skipAt 0 j = j.succ := by
  simp only [skipAt, Fin.succ]
  have h0 : ¬ (j.val < (0 : Fin (n + 1)).val) := by
    have : (0 : Fin (n + 1)).val = 0 := rfl
    omega
  simp only [h0, ↓reduceDIte]

theorem ratSum_extract {n : Nat} (k : Fin (n + 1)) (f : Fin (n + 1) → Rat) :
    ratSum (n + 1) f = f k + ratSum n (fun j => f (skipAt k j)) := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
    subst hk
    simp [ratSum]
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [ratSum, skipAt_zero]
    | succ k' =>
      have h0 : skipAt k'.succ 0 = 0 := by
        simp [skipAt]
      have hrest : (fun j : Fin n => f (skipAt k'.succ j.succ)) =
          (fun j : Fin n => f ((skipAt k' j).succ)) := by
        funext j
        simp only [skipAt]
        have hj : j.succ.val = j.val + 1 := rfl
        have hk : k'.succ.val = k'.val + 1 := rfl
        split
        next h =>
          have h' : j.val < k'.val := by omega
          simp [h', Fin.succ]
        next h =>
          have h' : ¬ (j.val < k'.val) := by omega
          simp [h', Fin.succ]
      change f 0 + ratSum (n + 1) (fun j => f j.succ) =
          f k'.succ + (f (skipAt k'.succ 0) + ratSum n (fun j => f (skipAt k'.succ j.succ)))
      rw [ih k' (fun j => f j.succ), h0, hrest]
      rw [← Rat.add_assoc, Rat.add_comm (f 0) (f k'.succ), Rat.add_assoc]

theorem ratSum_perm {n : Nat} (f : Fin n → Rat) (π πInv : Fin n → Fin n)
    (hL : ∀ x, πInv (π x) = x) (hR : ∀ y, π (πInv y) = y) :
    ratSum n (fun x => f (π x)) = ratSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p0 := π 0
    rw [ratSum_extract p0 f]
    simp only [ratSum]
    congr 1
    have hne1 : ∀ j : Fin n, π j.succ ≠ p0 := by
      intro j heq
      have := congrArg πInv heq
      rw [hL, hL] at this
      have := congrArg Fin.val this
      have hv0 : (0 : Fin (n + 1)).val = 0 := rfl
      have hvj : j.succ.val = j.val + 1 := rfl
      omega
    have hne2 : ∀ y : Fin n, πInv (skipAt p0 y) ≠ 0 := by
      intro y heq
      have := congrArg π heq
      rw [hR] at this
      exact skipAt_ne p0 y this
    let σ : Fin n → Fin n := fun j => unskipAt p0 (π j.succ) (hne1 j)
    let σInv : Fin n → Fin n := fun y =>
      unskipAt 0 (πInv (skipAt p0 y)) (hne2 y)
    have hσL : ∀ j, σInv (σ j) = j := by
      intro j
      simp only [σ, σInv]
      have hs : πInv (skipAt p0 (unskipAt p0 (π j.succ) (hne1 j))) = skipAt 0 j := by
        rw [skipAt_unskipAt, hL, skipAt_zero]
      rw [unskipAt_congr 0 _ (skipAt 0 j) hs _ (skipAt_ne 0 j), unskipAt_skipAt]
    have hσR : ∀ y, σ (σInv y) = y := by
      intro y
      simp only [σ, σInv]
      have hs : π ((unskipAt 0 (πInv (skipAt p0 y)) (hne2 y)).succ) = skipAt p0 y := by
        rw [← skipAt_zero, skipAt_unskipAt, hR]
      rw [unskipAt_congr p0 _ (skipAt p0 y) hs _ (skipAt_ne p0 y), unskipAt_skipAt]
    have hrew : (fun j => f (π j.succ)) = (fun j => f (skipAt p0 (σ j))) := by
      funext j
      simp only [σ]
      rw [skipAt_unskipAt]
    rw [hrew]
    exact ih (fun y => f (skipAt p0 y)) σ σInv hσL hσR

-- ============================================================================
-- 3. Chores EFX Definitions and Fundamental Invariances
-- ============================================================================

def NonnegInstance (m : Nat) (c : Fin 3 → Fin m → Rat) : Prop :=
  ∀ i : Fin 3, ∀ g : Fin m, 0 ≤ c i g

/-- Agent `i`'s total additive cost for agent `j`'s bundle under allocation `a`. -/
def bundleCostFor {m : Nat} (c : Fin 3 → Fin m → Rat) (i j : Fin 3)
    (a : Fin m → Fin 3) : Rat :=
  ratSum m (fun g => if a g == j then c i g else 0)

/-- Agent `i`'s total additive cost for their own bundle under `a`. -/
def bundleCost {m : Nat} (c : Fin 3 → Fin m → Rat) (i : Fin 3) (a : Fin m → Fin 3) : Rat :=
  bundleCostFor c i i a

def bundleCostWithout {m : Nat} (c : Fin 3 → Fin m → Rat) (i : Fin 3)
    (a : Fin m → Fin 3) (g0 : Fin m) : Rat :=
  ratSum m (fun g => if a g == i && g != g0 then c i g else 0)

/-- Exact EFX for additive chores: removing any chore `g` from envier `i`'s bundle
leaves cost `≤` `i`'s cost for `j`'s bundle. -/
def IsEFX {m : Nat} (c : Fin 3 → Fin m → Rat) (a : Fin m → Fin 3) : Prop :=
  ∀ i j : Fin 3, ∀ g : Fin m, a g = i → bundleCostWithout c i a g ≤ bundleCostFor c i j a

def AllEFX (m : Nat) : Prop :=
  ∀ c : Fin 3 → Fin m → Rat, NonnegInstance m c → ∃ a : Fin m → Fin 3, IsEFX c a

theorem bundleCostFor_nonneg {m : Nat} {c : Fin 3 → Fin m → Rat}
    (hc : NonnegInstance m c) (i j : Fin 3) (a : Fin m → Fin 3) :
    0 ≤ bundleCostFor c i j a := by
  apply ratSum_nonneg
  intro g
  split
  · exact hc i g
  · exact Rat.le_refl

theorem bundleCost_nonneg {m : Nat} {c : Fin 3 → Fin m → Rat}
    (hc : NonnegInstance m c) (i : Fin 3) (a : Fin m → Fin 3) :
    0 ≤ bundleCost c i a :=
  bundleCostFor_nonneg hc i i a

theorem bundleCostWithout_eq_sub {m : Nat} (c : Fin 3 → Fin m → Rat)
    (i : Fin 3) (a : Fin m → Fin 3) {g0 : Fin m} (hg0 : a g0 = i) :
    bundleCostWithout c i a g0 = bundleCost c i a - c i g0 := by
  unfold bundleCostWithout bundleCost bundleCostFor
  have hdiff : ratSum m (fun g => if a g == i && g != g0 then c i g else 0) + c i g0 =
      ratSum m (fun g => if a g == i then c i g else 0) := by
    cases m with
    | zero => exact g0.elim0
    | succ n =>
      rw [ratSum_extract g0 (fun g => if a g == i && g != g0 then c i g else 0)]
      rw [ratSum_extract g0 (fun g => if a g == i then c i g else 0)]
      have h0 : (if a g0 == i && g0 != g0 then c i g0 else 0) = 0 := by simp
      have h1 : (if a g0 == i then c i g0 else 0) = c i g0 := by simp [hg0]
      have hrest : (fun j => if a (skipAt g0 j) == i && skipAt g0 j != g0 then c i (skipAt g0 j) else 0) =
          (fun j => if a (skipAt g0 j) == i then c i (skipAt g0 j) else 0) := by
        funext j
        have hne : (skipAt g0 j != g0) = true := bne_iff_ne.mpr (skipAt_ne g0 j)
        simp [hne]
      rw [h0, h1, hrest, Rat.add_comm 0, Rat.add_zero, Rat.add_comm (c i g0)]
  rw [← hdiff, rat_add_sub_cancel]

theorem isEFX_of_ne {m : Nat} {c : Fin 3 → Fin m → Rat} (hc : NonnegInstance m c)
    {a : Fin m → Fin 3}
    (h : ∀ i j : Fin 3, i ≠ j → ∀ g : Fin m, a g = i → bundleCostWithout c i a g ≤ bundleCostFor c i j a) :
    IsEFX c a := by
  intro i j g hagi
  by_cases hij : i = j
  · subst hij
    rw [bundleCostWithout_eq_sub c i a hagi]
    exact rat_sub_le_self (hc i g)
  · exact h i j hij g hagi

/-- Row-wise positive scaling invariance of EFX. -/
theorem isEFX_scale_inv {m : Nat} {c : Fin 3 → Fin m → Rat} (scale : Fin 3 → Rat)
    (hs : ∀ i, 0 < scale i) {a : Fin m → Fin 3} (ha : IsEFX c a) :
    IsEFX (fun i g => scale i * c i g) a := by
  intro i j g hagi
  have h1 : bundleCostWithout (fun i g => scale i * c i g) i a g =
      scale i * bundleCostWithout c i a g := by
    unfold bundleCostWithout
    rw [← ratSum_scale_left]
    apply ratSum_congr
    intro x
    split <;> simp [Rat.mul_zero]
  have h2 : bundleCostFor (fun i g => scale i * c i g) i j a =
      scale i * bundleCostFor c i j a := by
    unfold bundleCostFor
    rw [← ratSum_scale_left]
    apply ratSum_congr
    intro x
    split <;> simp [Rat.mul_zero]
  rw [h1, h2]
  exact Rat.mul_le_mul_of_nonneg_left (ha i j g hagi) (Rat.le_of_lt (hs i))

/-- Agent permutation invariance of EFX. -/
theorem isEFX_perm_agents {m : Nat} {c : Fin 3 → Fin m → Rat}
    (π πInv : Fin 3 → Fin 3) (hL : ∀ i, πInv (π i) = i) (hR : ∀ i, π (πInv i) = i)
    {a : Fin m → Fin 3} (ha : IsEFX c a) :
    IsEFX (fun i g => c (π i) g) (fun g => πInv (a g)) := by
  intro i j g hagi
  have ha_g : a g = π i := by
    have := congrArg π hagi
    rwa [hR] at this
  have hbeq : ∀ (u : Fin 3) (v : Fin 3), (πInv u == v) = (u == π v) := by
    intro u v
    cases huv : u == π v with
    | true =>
      have huv' : u = π v := beq_iff_eq.mp huv
      rw [huv', hL]; simp
    | false =>
      apply Bool.eq_false_iff.mpr
      intro htrue
      have h1 : πInv u = v := beq_iff_eq.mp htrue
      have h2 := congrArg π h1
      rw [hR] at h2
      have : (u == π v) = true := beq_iff_eq.mpr h2
      rw [this] at huv
      contradiction
  have heq1 : bundleCostWithout (fun i g => c (π i) g) i (fun g => πInv (a g)) g =
      bundleCostWithout c (π i) a g := by
    unfold bundleCostWithout
    apply ratSum_congr
    intro x
    simp [hbeq (a x) i]
  have heq2 : bundleCostFor (fun i g => c (π i) g) i j (fun g => πInv (a g)) =
      bundleCostFor c (π i) (π j) a := by
    unfold bundleCostFor
    apply ratSum_congr
    intro x
    simp [hbeq (a x) j]
  rw [heq1, heq2]
  exact ha (π i) (π j) g ha_g

/-- Chore permutation invariance of EFX. -/
theorem isEFX_perm_chores {m : Nat} {c : Fin 3 → Fin m → Rat}
    (σ σInv : Fin m → Fin m) (hL : ∀ g, σInv (σ g) = g) (hR : ∀ g, σ (σInv g) = g)
    {a : Fin m → Fin 3} (ha : IsEFX c a) :
    IsEFX (fun i g => c i (σ g)) (fun g => a (σ g)) := by
  intro i j g hagi
  have h1 : bundleCostWithout (fun i g => c i (σ g)) i (fun g => a (σ g)) g =
      bundleCostWithout c i a (σ g) := by
    unfold bundleCostWithout
    have hne : ∀ x : Fin m, (x != g) = (σ x != σ g) := by
      intro x
      cases hxg : x == g with
      | true =>
        have hx : x = g := beq_iff_eq.mp hxg
        subst hx
        simp
      | false =>
        have hx : x ≠ g := fun heq => by
          subst heq
          simp at hxg
        have hσ : σ x ≠ σ g := fun heq => hx (by
          have := congrArg σInv heq
          rwa [hL, hL] at this)
        simp [bne_iff_ne.mpr hx, bne_iff_ne.mpr hσ]
    have heq : (fun x => if a (σ x) == i && (x != g) then c i (σ x) else 0) =
        (fun x => (fun y => if a y == i && (y != σ g) then c i y else 0) (σ x)) := by
      funext x
      simp [hne x]
    rw [heq]
    exact ratSum_perm (fun y => if a y == i && (y != σ g) then c i y else 0) σ σInv hL hR
  have h2 : bundleCostFor (fun i g => c i (σ g)) i j (fun g => a (σ g)) =
      bundleCostFor c i j a := by
    unfold bundleCostFor
    exact ratSum_perm (fun y => if a y == j then c i y else 0) σ σInv hL hR
  rw [h1, h2]
  exact ha i j (σ g) hagi

end EFX
