module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem NameSpanChartKindData.negLeNegTransLt {ω : TotalDegreeRegularCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity w.D q} {x : w.W.M.F} {e τ τ' ε T : ℝ}
    (h : w.NameSpanChartKindData ω n a β X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.DigitsCondition P n τ E (w.submoduleInProof_5 β X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.NameSpanChartKindData ω n a β X x (e + 4 * binEntropyBound (τ + τ') T) τ' ε := by
  unfold PairMemDomUpperData.NameSpanChartKindData at h ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω h le_rfl fun P hP hQ E' hEImpl => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.derivationInProof.distLeMul_7 P ha ha1Impl hE.valuationIdentity_2 hEImpl.valuationIdentity_2 (hE.integralBoundEqZero hEImpl) hτ (hT P hP)
  calc dist (w.polynomialIdentity P x) (w.derivationInProof.coneImpl P n a E')
      ≤ dist (w.polynomialIdentity P x) (w.derivationInProof.coneImpl P n a E) + dist (w.derivationInProof.coneImpl P n a E) (w.derivationInProof.coneImpl P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * binEntropyBound (τ + τ') T := add_le_add (hQ E hE) hd

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
