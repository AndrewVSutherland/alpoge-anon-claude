module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

open Classical in
theorem differentialEqAevalAeval {algebraMapInProof : ℝ} {m0 : ℕ} (hL : ModelCondition h algebraMapInProof m0) (ν : h.CharZeroInjectiveCondition) {P₁ P₂ : Finset (valuationSubringInProof L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) {subringMvPolynomial y₁ f₁ : h.W.M.F} {δ R₁ m : ℝ} (hδ : 0 < δ)
    (algebraMapInProof_163 : δ ≤ R₁) (dualInProof_2 : h.RangeStepCondition subringMvPolynomial) (xEqZero : h.RangeStepCondition y₁) (rangeIdentity_3 : h.RangeStepCondition f₁) (fpImpl : h.RangeStepCondition (subringMvPolynomial ⊞₂ y₁))
    (idealMvPowerSeries_4 : StepLogCondition subringMvPolynomial δ R₁) (my : StepLogCondition y₁ δ R₁) (memSupportIffCoeffSum : StepLogCondition f₁ δ R₁) (mp : StepLogCondition (subringMvPolynomial ⊞₂ y₁) δ R₁)
    (hE : h.heightImpl subringMvPolynomial - m ≤ h.heightImpl ((subringMvPolynomial ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (algebraMapInProof * R₁ * Real.log (2 * R₁ / δ)) - boundedDegreeMembership ν subringMvPolynomial + h.suppLog ν y₁ +
      ∑ p ∈ P₁, h.logCard p * (h.surjectiveIffValuation p).b (subringMvPolynomial ⊞₂ y₁) (ν.n p) +
      (h.heightImpl f₁ - ∑ p ∈ P₂, h.logCard p * (h.surjectiveIffValuation p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.logCard p * (h.surjectiveIffValuation p).b ((subringMvPolynomial ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box subringMvPolynomial y₁ δ R₁ hδ algebraMapInProof_163 dualInProof_2 xEqZero idealMvPowerSeries_4 my ν ∅ (by simp)
  have h2 := hL.box (subringMvPolynomial ⊞₂ y₁) f₁ δ R₁ hδ algebraMapInProof_163 fpImpl rangeIdentity_3 mp memSupportIffCoeffSum
    (⟨P₂, ν.n, ν.integralIdentity⟩ : h.CharZeroInjectiveCondition) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [SubmoduleMaskElimMaskData.suppLog, boundedDegreeMembership, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
