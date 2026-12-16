module
public import P.ThetaIntegralModels.JacobianMinorPatches.FractionRingRedCondition

namespace Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition

open MinorPatches

public theorem derivationCompAlgebraMap_2 : FrameMemberCondition := by
  intro R K _ _ _ g F B _ _ _ _ π f i d hJImpl hd b
  let D' : Derivation ℤ B K := d.compAlgebraMap B
  have hD : ∀ x, D' x = d (algebraMap B K x) := fun _ => rfl
  have key := congrArg D'.liftKaehlerDifferential ((π.partDerivative f).expand b)
  simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, hD,
    ← IsScalarTower.algebraMap_apply, hd, Algebra.smul_def] at key
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at key
  exact mul_left_cancel₀ hJImpl (key.trans (mul_comm _ _))

end Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition
