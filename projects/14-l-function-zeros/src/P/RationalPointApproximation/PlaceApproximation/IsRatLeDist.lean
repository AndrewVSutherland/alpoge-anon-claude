module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.GaloisReductionEstimates.RationalBoxSums.SuppIntegralIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory

theorem isRatLeDist_8 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {y z quantitativeInProof_31 quantitativeInProof_32 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : IsPolarToInvariants (quantitativeInProof_31 ⊞₂ quantitativeInProof_32))
    (hd₁ : dist y quantitativeInProof_31 ≤ ε₁) (hd₂ : dist z quantitativeInProof_32 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.algebraMapInProof * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.algebraMapInProof * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      radius (polynomialIff u) ≤ δ ∧ dist u (quantitativeInProof_31 ⊞₂ quantitativeInProof_32) ≤ 4 * (w.algebraMapInProof + 1) * (ε₁ + ε₂ + 5 * δ) := by
  classical
  have hm := ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.matrixIdentity_7 w.toExt
  have hR0Impl : 0 ≤ R₁ + R₂ := by linarith
  set R : ℝ := R₁ + R₂ with hSubmoduleConditionEqMaxSubmodule
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hq : 0 ≤ 4 * δ / R := by positivity
  have hc0 : 0 ≤ 1 - 4 * δ / R := by
    rw [sub_nonneg, div_le_one hIdealEqPosOfNeZero]; linarith
  set c : ℝ≥0 := ⟨1 - 4 * δ / R, hc0⟩ with hCEqAdd
  have hcvImpl : (c : ℝ) = 1 - 4 * δ / R := rfl
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcvImpl]; linarith
  have hcR : (c : ℝ) * R₁ + c * R₂ = R - 4 * δ := by
    rw [← mul_add, hcvImpl, ← hSubmoduleConditionEqMaxSubmodule]; field_simp
  have hB₁ : 0 ≤ B₁ := (ZeroFreeHalfPlane.Field.Ext.heightNonneg w.toExt hy.fin).trans hy.ht
  have hB₂ : 0 ≤ B₂ := (ZeroFreeHalfPlane.Field.Ext.heightNonneg w.toExt hz.fin).trans hz.ht
  have habs : |(c : ℝ) - ((1 : ℝ≥0) : ℝ)| = 4 * δ / R := by
    rw [hcvImpl, NNReal.coe_one, show 1 - 4 * δ / R - 1 = -(4 * δ / R) by ring, abs_neg, abs_of_nonneg hq]
  have hdy : dist (c • y) y ≤ 4 * δ / R * R₁ := by
    have e := RadialMetricAction.dist_smul_smul_eq_abs_sub c 1 y
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist y 0 ≤ R₁ := (hy.range.filterLeB hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hDistStrictBound : dist (c • z) z ≤ 4 * δ / R * R₂ := by
    have e := RadialMetricAction.dist_smul_smul_eq_abs_sub c 1 z
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist z 0 ≤ R₂ := (hz.range.filterLeB hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hsum : 4 * δ / R * R₁ + 4 * δ / R * R₂ = 4 * δ := by
    rw [← mul_add, ← hSubmoduleConditionEqMaxSubmodule]; field_simp
  have hy₁ := hy.smul c
  have hz₁ := hz.smul c
  have hLevelEqBy_2 : (c : ℝ) * R₁ ≤ R₁ := mul_le_of_le_one_left (by linarith) hc1
  have hLevelEqBy : (c : ℝ) * R₂ ≤ R₂ := mul_le_of_le_one_left (by linarith) hc1
  have hS1 : (c : ℝ) * R₁ + 2 * δ ≤ R + 1 := by linarith
  have hS2 : (c : ℝ) * R₂ + 2 * δ ≤ R + 1 := by linarith
  obtain ⟨y', z', f, h1, h2, h3, h4, h5, -⟩ :=
    ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.distBound_31 w.toSubmoduleMaskElimMaskData w.algebraMapInProof_5.box hy₁ hz₁ hδ hS1 hS2
  set x : w.W.M.F := y' ⊞₂ z' with hxdef
  have subringIdentity_57 : |y'.firstMoment| ≤ 2 * δ := by
    have e := ArithmeticProofFramework.L2Filtration.subLeDist_2 hm y' (c • y)
    rw [ArithmeticProofFramework.L2Filtration.mulIdentity_2, hy.mean, mul_zero, sub_zero] at e
    exact e.trans h1
  have mulRightInProof : |z'.firstMoment| ≤ 2 * δ := by
    have e := ArithmeticProofFramework.L2Filtration.subLeDist_2 hm z' (c • z)
    rw [ArithmeticProofFramework.L2Filtration.mulIdentity_2, hz.mean, mul_zero, sub_zero] at e
    exact e.trans h2
  have hmxImpl : |x.firstMoment| ≤ 4 * δ := by
    rw [hxdef, ArithmeticProofFramework.L2Filtration.addIdentity]
    exact (abs_add_le _ _).trans (by linarith)
  have hu := ZeroFreeHalfPlane.Field.Ext.IsRat.isMaximalIffAlgebraMap h3 h4
  have hCBound_2 : (c : ℝ) * B₁ + c * B₂ ≤ B₁ + B₂ := by
    have := mul_le_of_le_one_left hB₁ hc1
    have := mul_le_of_le_one_left hB₂ hc1
    linarith
  have hu' : w.IsRat x.shiftByNegFirstMoment (R + 1) (B₁ + B₂ + w.algebraMapInProof * (R + 1) * Real.log (2 * (R + 1) / δ)) :=
    hu.mono (by linarith) (h5.trans (by linarith))
  have hDistEqBy_32 : dist x.shiftByNegFirstMoment x ≤ 4 * δ := by
    have e := ArithmeticProofFramework.L2Filtration.distIdentity_12 hm x.shiftByNegFirstMoment x
    rw [ArithmeticProofFramework.L2Filtration.midEq hm, dist_self, ArithmeticProofFramework.L2Filtration.valueEqZero_13 hm] at e
    have hsq : dist x.shiftByNegFirstMoment x ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [e]
      have := abs_le.mp hmxImpl
      nlinarith
    nlinarith [dist_nonneg (x := x.shiftByNegFirstMoment) (y := x)]
  have hdx : dist x (quantitativeInProof_31 ⊞₂ quantitativeInProof_32) ≤ ε₁ + ε₂ + 8 * δ := by
    have hb := ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.distBound y' z' quantitativeInProof_31 quantitativeInProof_32
    have t1 := dist_triangle y' (c • y) quantitativeInProof_31
    have t2 := dist_triangle (c • y) y quantitativeInProof_31
    have t3Impl := dist_triangle z' (c • z) quantitativeInProof_32
    have univPiFinset := dist_triangle (c • z) z quantitativeInProof_32
    linarith
  have hε' : dist x.shiftByNegFirstMoment (quantitativeInProof_31 ⊞₂ quantitativeInProof_32) ≤ ε₁ + ε₂ + 12 * δ :=
    (dist_triangle _ x _).trans (by linarith)
  obtain ⟨u, hSpecEqFromSpec, hud, hupImpl⟩ :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.HundredSubsetBiUnionOfMemTheory.isRatLeAlgebraMap w hN ⟨x.shiftByNegFirstMoment, hu', hε'⟩ (by linarith) hδ (by linarith)
  refine ⟨u, hSpecEqFromSpec.mono le_rfl (le_of_eq (by ring)), hupImpl, hud.trans ?_⟩
  have hAlgebraMapLeT : (1 : ℝ) ≤ w.algebraMapInProof + 1 := by linarith [w.algebraMapInProof_5.hundred]
  have hε₁ : 0 ≤ ε₁ := (dist_nonneg).trans hd₁
  have hε₂ : 0 ≤ ε₂ := (dist_nonneg).trans hd₂
  have k := mul_le_mul_of_nonneg_right hAlgebraMapLeT (show 0 ≤ 3 * ε₁ + 3 * ε₂ + 8 * δ by linarith)
  nlinarith

end IsGaloisScTheory

end ArtinLSeries
