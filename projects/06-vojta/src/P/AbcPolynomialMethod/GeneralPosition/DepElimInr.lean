import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open Arithmetic.AllDegreesForm

namespace DepPrimeCondition_6

theorem surjectiveWittVector (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : WittVectorSubfieldCarrier p → WittVectorSubfieldCarrier p) := by
  have h := (WittVector.frobeniusEquiv p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end DepPrimeCondition_6

theorem depElimInr : DepPrimeCondition_6 := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.elimInr dep, ∃ x : WittVectorSubfieldCarrier p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (DepPrimeCondition_6.surjectiveWittVector p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
