import EFX.Defs
import EFX.Reductions
import EFX.Soundness

/-!
# Main Formal Theorem for `n = 3, m = 9` Additive Chores EFX

Composes:
1. `efx_of_canonical_alt` (`EFX/Reductions.lean`): Any nonnegative `(3, m)` instance (`m ≥ 3`)
   reduces, modulo `AllEFX (m - 1)` and the Shared-Cheapest-Chore Insertion Lemma,
   to `CanonicalAlt m`.
2. `badUnpruned_iff_badPruned` and `tree_sound` (`EFX/Soundness.lean`): Any finite binary
   split tree `t : SplitTree m` whose leaves refute
   `CanonicalAlt m c ∧ pathCond c ∧ ∀ a ∈ core, BadPrunedAlt hm c a`
   guarantees EFX existence on all `CanonicalAlt m` instances.

Together, given `AllEFX 8` and an externally verified refutation tree `t : SplitTree 9`
(audited independently across all 16,740 leaves via `Z3` and `cvc5 --check-proofs` in both
the `alt` and `zhang16` encodings), every nonnegative `(3, 9)` additive chores instance admits
an EFX allocation (`AllEFX 9`).
-/

namespace EFX

/-- End-to-end conditional theorem for `n = 3, m = 9` additive chores EFX. -/
theorem efx_3_9_from_verified_tree
    (h_m8 : AllEFX 8)
    (t : SplitTree 9)
    (h_leaves : TreeLeavesUnsat 9 (by decide) t (fun _ => True)) :
    AllEFX 9 :=
  efx_of_canonical_alt (k := 8) (by decide) h_m8
    (tree_sound (m := 9) (by decide) t h_leaves)

end EFX
