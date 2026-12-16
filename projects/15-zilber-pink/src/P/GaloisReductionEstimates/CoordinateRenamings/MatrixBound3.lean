module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound2
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaloisReductionEstimates.CoordinateRenamings.ValueNonpos

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {Γ Δ : Type}

theorem valueEqZero_131 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Indep Z Z')
    {a : PartitionPath MixedAlphabetIndex} (ha : a.IsFinitelySupportedFiltration) (hu : IsFixedByStabilizer Z (h.W.F a)) {x : h.W.M.F} (hx : IsFixedByStabilizer Z' x) (hx0 : x.firstMoment = 0) :
    polynomialMvPolynomial_2 (h.surjectiveIffValuation p) (h.W.F a) x = 0 := by
  have hu0 : (h.W.F a).firstMoment = 0 := (h.W.normIdentity ha).1
  haveI := h.isDense
  have hip : conePairing (h.W.F a) x = 0 := matrixEqZero_3 hZImpl (matrixCondition_6 ha) hu hx
  have hnn := valueNonneg_28 (h.surjectiveIffValuation p) hu0 hx0
  have hb := valueNonpos_3 hI p hZImpl ha hu hx hx0
  unfold polynomialMvPolynomial_2 at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem matrixBound_13 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Indep Z Z')
    {a : PartitionPath MixedAlphabetIndex} (ha : a.IsFinitelySupportedFiltration) (hu : IsFixedByStabilizer Z (h.W.F a)) {x : h.W.M.F} (hx : IsFixedByStabilizer Z' x) (hx0 : x.firstMoment = 0)
    {y : h.W.M.F} (hy : y.firstMoment = 0) :
    (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval x) + conePairing y (h.W.F a) ≤ (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (x ⊞₂ h.W.F a)) := by
  have hd := valueEqZero_131 hI p hZImpl ha hu hx hx0
  have h' := matrixBound_12 (h.surjectiveIffValuation p) hy hx0 (h.W.normIdentity ha).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h'
  exact h'

end ZeroFreeHalfPlane.Field.QuantitativeImpl
