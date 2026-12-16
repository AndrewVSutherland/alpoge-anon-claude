module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.GaloisGeometryBaseChange.ResidueStepBounds.HeightBound
public import P.GaloisReductionEstimates.RationalPointHeights.ValueNonneg
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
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

theorem disjointLeDist {algebraMapInProof : ℝ} {m0 : ℕ} (hL : ModelCondition h algebraMapInProof m0) {y : h.W.M.F} {R B δ : ℝ} {I I₀ : Finset MixedAlphabetIndex}
    (hy : h.IsRat y R B) (hI : RenamingDisjointCondition I y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    ∃ (y' : h.W.M.F) (J : Finset MixedAlphabetIndex), Disjoint J I₀ ∧ h.RangeStepCondition y' ∧ StepLogCondition y' δ (algebraMapInProof * R + 2) ∧
      RenamingDisjointCondition (I ∪ J) y' ∧ radius (polynomialIff y') ≤ 3 * δ ∧ dist y' y ≤ algebraMapInProof * radius (polynomialIff y) + 3 * δ ∧
      h.heightImpl y' ≤ B + algebraMapInProof * R * Real.log (2 * R / δ) ∧
      ∀ ν : h.CharZeroInjectiveCondition, h.suppLog ν y' ≤ h.suppLog ν y + algebraMapInProof * R * Real.log (2 * R / δ) +
        (algebraMapInProof * radius (polynomialIff y) + 3 * δ) * h.suppLog_2 ν := by
  obtain ⟨y₁, J, hJImpl, hI₁, hr₁, hd₁, hp₁, hPowBound_73⟩ := hL.algebraMapInProof_18 y R B δ I I₀ hy hI hR hδ hδ1
  obtain ⟨w, withZeroInProof, hWMemM, hwI, derivationInProof_133, hWLeD⟩ :=
    SqrtOneTopUniqueTheory.heightBound_3 h.toExt (R' := algebraMapInProof * R + 2) hδ hr₁.fin hr₁.range (by linarith) hI₁
  refine ⟨w, J, hJImpl, withZeroInProof, hWMemM, hwI, ?_, ?_, ?_, ?_⟩
  · have := ShareDistSmulTheory.distBound_16 w y₁
    linarith
  · have := dist_triangle w y₁ y
    linarith
  · have := hr₁.ht
    exact derivationInProof_133.trans this
  · intro ν
    have htsImpl := valueNonneg_25 h ν
    have hb := distUnfold h ν w y₁
    have hDw : h.suppLog ν w = h.heightImpl w - boundedDegreeMembership ν w := rfl
    have hDy : h.suppLog ν y₁ = h.heightImpl y₁ - boundedDegreeMembership ν y₁ := rfl
    have hb' := (abs_le.mp hb).1
    have h1 : dist w y₁ * h.suppLog_2 ν ≤ 2 * δ * h.suppLog_2 ν :=
      mul_le_mul_of_nonneg_right hWLeD htsImpl
    have h2 : dist y₁ y * h.suppLog_2 ν ≤ (algebraMapInProof * radius (polynomialIff y) + δ) * h.suppLog_2 ν :=
      mul_le_mul_of_nonneg_right hd₁ htsImpl
    have h3 := hPowBound_73 ν
    rw [hDw]
    nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
