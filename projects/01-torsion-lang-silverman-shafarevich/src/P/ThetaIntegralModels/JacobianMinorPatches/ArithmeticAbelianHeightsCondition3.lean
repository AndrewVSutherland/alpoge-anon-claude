module
public import P.ThetaIntegralModels.JacobianMinorPatches.IntegerNatural

@[expose] public section

namespace Arithmetic.AbelianHeights.MinorPatches

def RatFuncOpenCondition : Prop :=
  ∃ (F : OpenFrameMemberRedData ℤ (RatFunc ℚ) 0) (i : F.Open) (E : Fin 0 → F.carrierInProof_4),
    F.den i * F.minor E = 1 ∧ ∀ (k : Type) [Field k], Nonempty (F.NumberFieldFinrankCondition k)

def ArithmeticAbelianHeightsCondition_275 : Prop := UniformCechExactness.IsNoetherianRingLinearOrderCondition → RatFuncOpenCondition

end Arithmetic.AbelianHeights.MinorPatches
