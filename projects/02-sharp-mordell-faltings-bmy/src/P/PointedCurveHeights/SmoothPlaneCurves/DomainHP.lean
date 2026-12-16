import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.ToFunMapOne
import P.PointedCurveHeights.SmoothPlaneCurves.YEqZero
import P.PointedCurveHeights.SmoothPlaneCurves.MvPowerSeries
import P.PointedCurveHeights.SmoothPlaneCurves.SubmoduleEqTop

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves

open StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreesDefDomainTheory

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private lemma submoduleEqTop_31 (hB : IsHomogeneousEvalCondition_3) (hK : FamCardCondition) {δ : ℕ} {G : SubfieldWittVectorCondition D} {X : Fin 3 → D⸨X⸩}
    (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) (hD : IsField D) :
    Submodule.span D (Set.range (genusInProof_4 δ E)) = ⊤ := by
  let := hD.toField
  exact StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfXPowOfNeIteCondEqFalseTheory.submoduleEqTop_14 hB hK hP hE fun c =>
    (StepProofs.SubmoduleFieldSubmoduleOfCarrier.DomainOrderTopSingleLeTheory.sumIffCoeff hB hK hP hE c).mp

end Domain

theorem hPInProof : ArithmeticCondition_490 := by
  intro hB hK δ R _ G X hP
  refine ⟨genusInProof_4 δ (fun n => aevalLeRfl hP (n + 1)), fun R' _ _ φ => ?_⟩
  have hP' := evalPderivMapGt hB hP φ
  have hE := addGt_66 hB hP φ
  simp only [← genusIdentity_2 hP φ]
  exact ⟨StepProofs.SubmoduleFieldSubmoduleOfCarrier.DomainOrderTopSingleLeTheory.sumIffCoeff hB hK hP' hE,
    StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfXPowOfNeDegreeOfSubLeTheory.yEqZero_19 hB hK hP' hE, submoduleEqTop_31 hB hK hP' hE⟩

end Arithmetic.MilnorWood.PlaneCurves
