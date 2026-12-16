import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfMulEqDegreeOfTheory

open Arithmetic.MilnorWood.PlaneCurves

variable {R : Type} [CommRing R] [IsDomain R]

theorem qEqZero_2 (hK : FamCardCondition) {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩}
    (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {n : ℕ} {H : SubfieldWittVectorCondition R} (hH : H.IsHomogeneous n) (hdegImpl : degreeOf 2 H < δ)
    (h0 : aeval X H = 0) : H = 0 := by
  obtain ⟨Q, rfl⟩ := hK δ R G X hP n H hH h0
  by_contra hNeInProof
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hNeInProof) (right_ne_zero_of_mul hNeInProof)] at hdegImpl
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, hP.2.2.1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  omega

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfMulEqDegreeOfTheory
