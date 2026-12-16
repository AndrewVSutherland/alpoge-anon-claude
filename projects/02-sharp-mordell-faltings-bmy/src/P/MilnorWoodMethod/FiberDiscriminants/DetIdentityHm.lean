import P.MilnorWoodMethod.FiberDiscriminants.ExistsMonic
import P.MilnorWoodMethod.FiberDiscriminants.MonicEqNatDegree

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem detIdentityHm : ArithmeticCondition_354 := fun hG hF A γ k φ f hA hk hφ hf =>
  ⟨existsMonic hF hA hk hφ hf,
    fun _ _ _ T hM => detIdentity_15 ((hF A γ k φ f hA hk hφ hf).2.2.1 T) hM,
    fun _ _ hD hb => hD.ofApplyEqRange hF hA hk hφ hf hb,
    fun _ _ i _ _ hB hm hm' hD hD' => monicEqNatDegree_8 hG hF i hA hB hk hφ hf hm hm' hD hD'⟩

end Arithmetic.MilnorWood.PointedCurveAlgebra
