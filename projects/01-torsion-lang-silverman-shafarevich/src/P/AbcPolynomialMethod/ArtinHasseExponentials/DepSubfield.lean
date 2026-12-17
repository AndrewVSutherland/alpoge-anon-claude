import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.AllDegreesForm

theorem depSubfield_9 (hF : PrimeDepCondition_27) (hL : PrimeDepCondition_31) : PrimeDepCondition_14 := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := existsPowIdentityPadicInt (p := p)
  obtain ⟨π, hπ, hENNRealEqBy⟩ := hF p dep c hc
  refine ⟨π, depInProof_23 p dep c (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p), depInProof_26 dep c (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p), hπ, hENNRealEqBy, ?_⟩
  intro A _ _ D t ht hCutEqMin
  obtain ⟨ϱ, ν, hl, htrImpl⟩ := hL p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) c hc A D t ht hCutEqMin
  exact ⟨ϱ, ν, hl, fun x y hxy => htrImpl x y hxy⟩

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
