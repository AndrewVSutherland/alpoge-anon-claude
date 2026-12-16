module

public import P.GaloisReductionEstimates.RationalPointHeights.AlgebraMapBound2
import P.RationalPointApproximation.PlaceApproximation.IsRatExt
import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem LamDenseIsDenseLamData.heightBound_19 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) {y : h.W.M.F} {R B δ : ℝ}
    (hy : h.IsRat y R B) (hδ : 0 < δ) :
    ∃ y' : h.W.M.F, h.RangeStepCondition y' ∧ StepLogCondition y' δ (R + 2 * δ) ∧ h.heightImpl y' ≤ h.heightImpl y ∧ dist y' y ≤ 2 * δ ∧
      |y'.firstMoment| ≤ 2 * δ ∧ radius (polynomialIff y') ≤ radius (polynomialIff y) + 2 * δ ∧
      ∀ ν : ToExtValuationSubringSuppToExtData S, ν.DsImpl y' ≤ ν.DsImpl y +
        4 * δ * (aevalIdentity_4 S ν.supp + ∑ p ∈ ν.supp, h.logCard p * dist (ν.n p) L2Point.o) := by
  have hy' : h.IsRat y R (h.heightImpl y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, withZeroInProof, hWMemM, derivationInProof_133, hWLeD, hwmImpl⟩ := ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.inlBound hy' hδ le_rfl
  have hm := ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.matrixIdentity_7 h.toExt
  have hy0 : y.firstMoment = 0 := hy.mean
  have hyc : y.shiftByNegFirstMoment = y := ZeroFreeHalfPlane.xIdentity_3 hy0
  have hdc : dist w.shiftByNegFirstMoment y ≤ 2 * δ := by
    have e := L2Filtration.distBound_2 hm w y
    rw [hyc] at e
    linarith
  refine ⟨w, withZeroInProof, ⟨hWMemM.1, hWMemM.2.1, hWMemM.2.2⟩, derivationInProof_133, hWLeD, hwmImpl, ?_, ?_⟩
  · have e := ShareDistSmulTheory.distBound_16 w y
    linarith
  · intro ν
    have key : ∀ p ∈ ν.supp, (S p).off y + (S p).b y (ν.n p) ≤
        (S p).off w + (S p).b w (ν.n p) + 4 * δ * ((S p).len + dist (ν.n p) L2Point.o) := by
      intro p _
      have ho := (S p).distUnfold_2 w.shiftByNegFirstMoment y (L2Filtration.valueEqZero_13 hm w) hy0
      rw [← (S p).unfoldMatrixIdentityEq w] at ho
      have hb := ZeroFreeHalfPlane.subLeDist_6 (S p).surjectiveIffValuation (L2Filtration.valueEqZero_13 hm w) hy0 (ν.integralIdentity p)
      have hbc : (S p).b w.shiftByNegFirstMoment (ν.n p) = (S p).b w (ν.n p) := by
        have e := (S p).surjectiveIffValuation.natAbsEqMul 1 (-w.firstMoment) w (ν.n p)
        rw [one_smul, NNReal.coe_one, one_mul] at e
        exact e
      change |(S p).b w.shiftByNegFirstMoment (ν.n p) - (S p).b y (ν.n p)| ≤ dist w.shiftByNegFirstMoment y * dist (ν.n p) L2Point.o at hb
      rw [hbc] at hb
      have hlen := (S p).expNonneg
      have hd0Impl : 0 ≤ dist (ν.n p) L2Point.o := dist_nonneg
      have e1 : dist w.shiftByNegFirstMoment y * (S p).len ≤ 2 * δ * (S p).len := mul_le_mul_of_nonneg_right hdc hlen
      have e2 : dist w.shiftByNegFirstMoment y * dist (ν.n p) L2Point.o ≤ 2 * δ * dist (ν.n p) L2Point.o :=
        mul_le_mul_of_nonneg_right hdc hd0Impl
      have a1 := (abs_le.1 ho).1
      have a2 := (abs_le.1 hb).1
      have a3 : 0 ≤ δ * (S p).len := mul_nonneg hδ.le hlen
      have a4Impl : 0 ≤ δ * dist (ν.n p) L2Point.o := mul_nonneg hδ.le hd0Impl
      nlinarith
    have hwt : ∀ p : valuationSubringInProof L, 0 ≤ h.logCard p := fun p =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hs : ∑ p ∈ ν.supp, h.logCard p * ((S p).off y + (S p).b y (ν.n p)) ≤
        ∑ p ∈ ν.supp, h.logCard p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) L2Point.o)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (key p hp) (hwt p)
    have hsplit : ∑ p ∈ ν.supp, h.logCard p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) L2Point.o)) =
        ∑ p ∈ ν.supp, h.logCard p * ((S p).off w + (S p).b w (ν.n p)) +
          (4 * δ * ∑ p ∈ ν.supp, h.logCard p * (S p).len +
            4 * δ * ∑ p ∈ ν.supp, h.logCard p * dist (ν.n p) L2Point.o) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [ToExtValuationSubringSuppToExtData.DsImpl, aevalIdentity_4]
    nlinarith [hs, hsplit, derivationInProof_133]

theorem SubmoduleMaskElimMaskData.polynomialIffBound_3 (h : SubmoduleMaskElimMaskData L) (y z : h.W.M.F) : radius (polynomialIff (y ⊞₂ z)) ≤ radius (polynomialIff y) + radius (polynomialIff z) := by
  obtain ⟨indepInProof_45, -, hdy⟩ := h.matrixConditionEqMatrix y
  obtain ⟨reflInProof_9, -, hDistStrictBound⟩ := h.matrixConditionEqMatrix z
  have hN : IsPolarToInvariants (h.matrixInProof_12 y ⊞₂ h.matrixInProof_12 z) := h.isClosedMatrixCondition.2.1 _ _ indepInProof_45 reflInProof_9
  have hp0 : polynomialIff (h.matrixInProof_12 y ⊞₂ h.matrixInProof_12 z) = 0 := (ResidueGeometry.matrixConditionIffPolynomialIff _).1 hN
  calc radius (polynomialIff (y ⊞₂ z)) ≤ radius (polynomialIff (h.matrixInProof_12 y ⊞₂ h.matrixInProof_12 z)) + dist (y ⊞₂ z) (h.matrixInProof_12 y ⊞₂ h.matrixInProof_12 z) :=
        ShareDistSmulTheory.distBound_16 _ _
    _ = dist (y ⊞₂ z) (h.matrixInProof_12 y ⊞₂ h.matrixInProof_12 z) := by rw [hp0]; simp [radius]
    _ ≤ dist y (h.matrixInProof_12 y) + dist z (h.matrixInProof_12 z) := distBound _ _ _ _
    _ = radius (polynomialIff y) + radius (polynomialIff z) := by rw [dist_comm y, hdy, dist_comm z, hDistStrictBound]

end ArtinLSeries
