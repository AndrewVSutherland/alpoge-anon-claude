import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry)

theorem depHcont_2 : ArithmeticAllDegreesFormCondition_81 := by
  intro htargetInProof_3 hMod hClosedBallCons argumentInProof_19 logNonnegDep logNonnegDep_2 hLen logNonneg_4 ι _ _ dep p _ _ W n ζ ξ κ l E P ok hCutEqMin s hp hDepPos_3 hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := logNonnegDep_2 dep p W n ζ ξ κ l E P s hMod argumentInProof_19 hp hDepPos_3 hcont hunif ok
  obtain ⟨h, χ, hENNRealEqBy, htrImpl⟩ := logNonnegDep dep p W.M κ d.aMemIntermediateField P D m htargetInProof_3 ok hCutEqMin
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact hLen dep p W n ζ ξ κ l E d P hClosedBallCons hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := logNonneg_4 dep p D y
    exact ⟨x, χ y, hENNRealEqBy y, htrImpl x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
