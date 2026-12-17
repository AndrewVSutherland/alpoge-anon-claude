import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition
import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.AllDegreesForm

def PrimeDepCondition_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), WittVectorRangeCoeffToZModData p c → ∃ π : ∀ N : ℝ, idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) dep →ₗ[ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p] DualSubmoduleDepCarrier p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) N,
    DepSurjSurjectiveDepData p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) π (depInProof_23 p dep c (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) ∧
      ∀ y : ι → WittVectorSubfieldCarrier p, MvPolynomialConstantCoeffCondition π (depInProof_26 dep c (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) y) y

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
