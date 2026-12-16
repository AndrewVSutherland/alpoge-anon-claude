module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries

theorem jInvInProof (valuationWithZero_4 : NumberFieldWeierstrassCurveCondition_82) (hradImpl : NumberFieldPrimeCondition_21)
    (argumentInProof_46 : NumberFieldWeierstrassCurveCondition_64) : NumberFieldWeierstrassCurveCondition_97 :=
  fun F _ _ W p hΔ hp hPBound_4 hN =>
    ⟨hradImpl F (jInv W) p hp (valuationWithZero_4 F W p hΔ hp hPBound_4 hN), argumentInProof_46 F W p hΔ hp hPBound_4 hN⟩

end Arithmetic.Variants.ModularFormHeights
