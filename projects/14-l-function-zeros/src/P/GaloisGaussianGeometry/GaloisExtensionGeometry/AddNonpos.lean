module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.ToNNRealCoeToNNReal
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AppMem
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.Single
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.ExtDense
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AtTopHQCondition
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.HxsCoeEqZeroTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem normIdentityNegZeroEq (h : SubmoduleMaskElimMaskData L) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) : (h.W.F x).shiftByNegFirstMoment = h.W.F x := by
  rw [L2Filtration.shiftByNegFirstMoment, (h.W.normIdentity hx).1, neg_zero, L2Filtration.natAbsEqX]

private theorem addLeDist_3 (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration)
    (ihInProof_2 : L2Filtration.IsOpposite (h.W.F x) (h.W.F x')) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X) (hn : (h.surjectiveIffValuation p).integralIdentity n = 0)
    (ξ : ℝ≥0) (hξ : ξ ≠ 0) :
    (ξ : ℝ) * ((h.surjectiveIffValuation p).b (h.W.F x) n + (h.surjectiveIffValuation p).b (h.W.F x') n) ≤ dist n L2Point.o ^ 2 := by
  set y := h.W.F x with hy
  set y' := h.W.F x' with hy'
  have hValueNeZero_17 : (0 : ℝ) < ξ := lt_of_le_of_ne ξ.2 (fun e => hξ (NNReal.coe_eq_zero.mp e.symm))
  obtain ⟨hr, -, hd⟩ := matrixIdentity_21 (show y ⊞₂ y' = 0 from ihInProof_2)
  have hxs : (x.dilate ξ).IsFinitelySupportedFiltration := aevalIffImpMap.scale hx hValueNeZero_17
  have hxs' : (x'.dilate ξ).IsFinitelySupportedFiltration := aevalIffImpMap.scale hx' hValueNeZero_17
  have hs : h.W.F (x.dilate ξ) = ξ • y := h.W.scale ξ x hξ hx
  have hs' : h.W.F (x'.dilate ξ) = ξ • y' := h.W.scale ξ x' hξ hx'
  have iso := h.distIdentity_22 p hxs hxs'
  rw [normIdentityNegZeroEq h hxs, normIdentityNegZeroEq h hxs', hs, hs', RadialMetricAction.distIdentity, hd] at iso
  have hc : (ξ • y).shiftByNegFirstMoment = ξ • y := by rw [← hs]; exact normIdentityNegZeroEq h hxs
  have hc' : (ξ • y').shiftByNegFirstMoment = ξ • y' := by rw [← hs']; exact normIdentityNegZeroEq h hxs'
  have B := ((h.surjectiveIffValuation p).matrixEqDist (ξ • y) (ξ • y)).2 n hn
  have B' := ((h.surjectiveIffValuation p).matrixEqDist (ξ • y') (ξ • y')).2 n hn
  rw [hc, valuationIdentity_3] at B
  rw [hc', valuationIdentity_3, hr] at B'
  have e := (h.surjectiveIffValuation p).natAbsEqMul ξ 0 y n
  have e' := (h.surjectiveIffValuation p).natAbsEqMul ξ 0 y' n
  rw [L2Filtration.natAbsEqX] at e e'
  rw [e] at B
  rw [e'] at B'
  have triImpl := dist_triangle_left ((h.surjectiveIffValuation p).isUnitIffEval (ξ • y)) ((h.surjectiveIffValuation p).isUnitIffEval (ξ • y')) n
  rw [iso] at triImpl
  have hr0 : 0 ≤ radius y := valueNonneg y
  have ha := dist_nonneg (x := n) (y := (h.surjectiveIffValuation p).isUnitIffEval (ξ • y))
  have hb := dist_nonneg (x := n) (y := (h.surjectiveIffValuation p).isUnitIffEval (ξ • y'))
  nlinarith [sq_nonneg (dist n ((h.surjectiveIffValuation p).isUnitIffEval (ξ • y)) - dist n ((h.surjectiveIffValuation p).isUnitIffEval (ξ • y'))),
    mul_nonneg hValueNeZero_17.le hr0, mul_le_mul triImpl triImpl (by positivity) (by positivity)]

theorem addNonpos_2 (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration)
    (ihInProof_2 : L2Filtration.IsOpposite (h.W.F x) (h.W.F x')) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X) (hn : (h.surjectiveIffValuation p).integralIdentity n = 0) :
    (h.surjectiveIffValuation p).b (h.W.F x) n + (h.surjectiveIffValuation p).b (h.W.F x') n ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  set s := (h.surjectiveIffValuation p).b (h.W.F x) n + (h.surjectiveIffValuation p).b (h.W.F x') n with hsdef
  set N := dist n L2Point.o ^ 2 with hN
  have inlInr : 0 ≤ N := sq_nonneg _
  set ξ : ℝ≥0 := ⟨(N + 1) / s, by positivity⟩ with intermediateFieldMemAdjoinSimple_2
  have hξ : ξ ≠ 0 := by
    intro e
    have : ((N + 1) / s : ℝ) = 0 := congrArg NNReal.toReal e
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1 <;> linarith
  have key := addLeDist_3 h p hx hx' ihInProof_2 n hn ξ hξ
  have : (ξ : ℝ) * s = N + 1 := by
    show (N + 1) / s * s = N + 1
    field_simp
  linarith

end ArtinLSeries.PlaceApproximation.HxsCoeEqZeroTheory
