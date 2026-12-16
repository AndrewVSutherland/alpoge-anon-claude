import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckBound
set_option autoImplicit false

namespace CanonicalHeights.P
theorem evalInProof_2 : CanonicalHeights.MatrixDetCondition_7 := by
  intro v r r' A A' S T l l' α α' d d' t analyticAtInProof h h' α0 b
  have n : ∀ (B : Matrix (Fin r) (Fin r) Q) i j, v (B i j) ≤ dNotMemAdjoin v (B i) := fun B i j => le_ciSup (f := fun j => v (B i j)) (Finite.bddAbove_range _) j
  by_cases u : IsNonarchimedean v
  · exact PushLamCondition.rangeEqIdeal v (w := fun _ => 1) (fun _ => zero_le_one) (PushLamCondition.sumLeMul v u) (fun _ => by rw [wt, if_pos u, one_pow, mul_one]) (n A) (n A') d d' t analyticAtInProof h h' α0 b
  · exact PushLamCondition.rangeEqIdeal v (w := fun m => m) (fun _ => Nat.cast_nonneg _) (PushLamCondition.finiteDimensionalNeIsIntegral v) (fun q => by
      rw [wt, if_neg u]
      exact_mod_cast PushLamCondition.ackBound q) (n A) (n A') d d' t analyticAtInProof h h' α0 b
end CanonicalHeights.P
