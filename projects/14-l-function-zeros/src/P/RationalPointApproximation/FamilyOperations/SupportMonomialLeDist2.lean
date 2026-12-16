module

public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist2
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

variable {Γ : Type} [Fintype Γ]

theorem rationalPoint_2 (y : FamImpl w Γ) (X₀ : MixedSampleSpace → Γ) (hValuationIdentity_3 : IsUniformLocal X₀) {R D o : ℝ}
    (h : w.IsHomogeneousSubalgebraCondition (y.Y X₀) R D o) : RationalPointInProof y R D o := by
  intro X hX
  obtain ⟨g, rfl⟩ := IsUniformLocal.conj hValuationIdentity_3 hX
  obtain ⟨u, hu, hd⟩ := h
  rw [← y.eqv g X₀ hValuationIdentity_3]
  refine ⟨g • u, IsRat.g w.bGt hu g, ?_⟩
  rw [_root_.dist_smul]
  exact hd

theorem supportMonomialLeDist_3 {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ} (hν : Function.Injective ν) {t : ℝ≥0}
    (ht : 1 ≤ t) {R₀ : ℕ} {z : Fin k → FamImpl w Γ} {R D o : ℝ} (h : ∀ v, RationalPointInProof (z v) R D o)
    (hR : t * (R + o) + 4 ≤ R₀) (X₀ : MixedSampleSpace → Γ) (hValuationIdentity_3 : IsUniformLocal X₀) :
    ∃ (mvPolynomialInProof_7 : Fin k → w.A.M.F) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 v) R₀),
      (∀ v, w.A.IsFiniteStepGenerated (mvPolynomialInProof_7 v)) ∧ (∀ v, w.d.D (mvPolynomialInProof_7 v) ≤ t * D) ∧
      (∀ v, dist (mvPolynomialInProof_7 v) (t • (z v).Y X₀) ≤ t * o + 4) ∧
      ∀ pt : ℤ × ℤ, GcdCondition ν pt →
        RationalPointInProof (aevalEqAlgebraMap hν pt t R₀ z) (R₀ / t + o + 5 / t)
          (w.d.D ((dataInProof hν mvPolynomialInProof_7 R₀ hz).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 10 / t) := by
  classical
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have ht1Impl : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0Impl : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1Impl
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have zeroLeCardDistinct : (0 : ℝ) < k * t := mul_pos hk0Impl ht0Impl
  have hu0 : ∀ v, ∃ u : w.A.M.F, IsRat w.d u R D ∧ dist u ((z v).Y X₀) ≤ o := fun v => h v X₀ hValuationIdentity_3
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg t.2 ho
  have hValuationEqBy : (t : ℝ) * R + 2 * 1 ≤ R₀ := by nlinarith
  have hr : ∀ v, ∃ y' : w.A.M.F, w.A.IsFiniteStepGenerated y' ∧ StepLogCondition y' 1 (t * R + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u v) ≤ 2 * 1 ∧ |y'.firstMoment| ≤ 2 * 1 := by
    intro v
    obtain ⟨y', h1, h2, h3, h4, h5, -, -⟩ := AbsLtOfSqLtSqIntegralSubRightEqTheory.addLeDist w.bGt ((hu v).smul w.bGt t) one_pos
    exact ⟨y', h1, h2, h3, h4, h5⟩
  choose mvPolynomialInProof_7 hfin realInProof_63 hD hdu spanUniv_33 using hr
  have hlab : ∀ v, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 v) R₀ := by
    intro v
    obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := realInProof_63 v
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · apply top_unique
      rw [← prodEqMul]
      exact (mvPolynomialInProof_7 v).anti (by linarith)
    · apply maxLeMaxRightMap
      push_cast
      linarith
  have hSupIdentity : ∀ v, (mvPolynomialInProof_7 v).truncate (R₀ : ℝ≥0) = mvPolynomialInProof_7 v := by
    intro v
    obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := realInProof_63 v
    apply L2Filtration.ext
    funext a
    rw [L2Filtration.stepIdentity]
    split_ifs with h1 h2
    · symm
      apply top_unique
      rw [← prodEqMul]
      exact (mvPolynomialInProof_7 v).anti (by push_cast at h1; linarith)
    · rfl
    · symm
      apply maxLeMaxRightMap
      push_cast at h2
      linarith
  have hDistStrictBound : ∀ v, dist (mvPolynomialInProof_7 v) (t • (z v).Y X₀) ≤ t * o + 2 := by
    intro v
    calc dist (mvPolynomialInProof_7 v) (t • (z v).Y X₀) ≤ dist (mvPolynomialInProof_7 v) (t • u v) + dist (t • u v) (t • (z v).Y X₀) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
          exact add_le_add (hdu v) (mul_le_mul_of_nonneg_left (hud v) t.2)
      _ = t * o + 2 := by ring
  have hDistEqBy_9 : ∀ v, dist (mvPolynomialInProof_7 v) (BinaryForms.roundedTruncation R₀ (t • (z v).Y X₀)) ≤ t * o + 3 := by
    intro v
    set x := t • (z v).Y X₀ with hx
    have e1 : dist (x.truncate (R₀ : ℝ≥0)) (BinaryForms.roundedTruncation R₀ x) ≤ 1 := by
      have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (x.truncate (R₀ : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have e2 : dist (mvPolynomialInProof_7 v) (x.truncate (R₀ : ℝ≥0)) ≤ dist (mvPolynomialInProof_7 v) x := by
      calc dist (mvPolynomialInProof_7 v) (x.truncate (R₀ : ℝ≥0)) = dist ((mvPolynomialInProof_7 v).truncate (R₀ : ℝ≥0)) (x.truncate (R₀ : ℝ≥0)) := by
            rw [hSupIdentity v]
        _ ≤ dist (mvPolynomialInProof_7 v) x := by simpa using (L2Filtration.lipschitzWithGtLam (R₀ : ℝ≥0)).dist_le_mul (mvPolynomialInProof_7 v) x
    calc dist (mvPolynomialInProof_7 v) (BinaryForms.roundedTruncation R₀ x) ≤ dist (mvPolynomialInProof_7 v) (x.truncate (R₀ : ℝ≥0)) + dist (x.truncate (R₀ : ℝ≥0)) (BinaryForms.roundedTruncation R₀ x) :=
          dist_triangle _ _ _
      _ ≤ (t * o + 2) + 1 := add_le_add (e2.trans (hDistStrictBound v)) e1
      _ = t * o + 3 := by ring
  refine ⟨mvPolynomialInProof_7, hlab, hfin, hD, fun v => (hDistStrictBound v).trans (by linarith), fun pt hptImpl => ?_⟩
  obtain ⟨hg, hoff⟩ := hptImpl
  have hcop : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have hoff' : ∀ v, matrixInProof_13 (ν v) 0 0 * pt.1 + matrixInProof_13 (ν v) 0 1 * pt.2 ≠ 0 := by
    intro v h'
    apply hoff v
    simp [matrixInProof_13] at h'
    linarith
  set E := dataInProof hν mvPolynomialInProof_7 R₀ hlab with hE
  have hDivisorsImageNeCur : E.subalgebraMvPolynomial (atTopElim pt) :=
    zeroNeOneMatrix (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) hcop hoff' mvPolynomialInProof_7 R₀ hlab
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := hDivisorsImageNeCur.1
  have hF : E.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) = E.ringHomBound ((pt.1 : ℚ), (pt.2 : ℚ)) := BinaryForms.Data.stepIdentityUnusedVariablesEq E hDivisorsImageNeCur
  have hVolumeNeTop : w.A.IsFiniteStepGenerated (E.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [hF]
    exact ArithmeticGaussianGeometry.imageSubset E hfin _
  have hCardLeR : (E.sumR : ℝ) = k * R₀ := mulIdentity_74 _ _ _ mvPolynomialInProof_7 R₀ hlab
  have hLinearIndependentGt : StepCondition (E.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) (k * R₀) := by
    rw [← hCardLeR]
    exact leBotIffLtCeil (BinaryForms.Data.onePointInfty E hq0Impl)
  have hMulEqBy_80 : |(E.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).firstMoment| ≤ 2 * k := by
    rw [BinaryForms.Data.sumIdentity_3 E hq0Impl]
    calc |∑ v, (E.z v).firstMoment| ≤ ∑ v, |(E.z v).firstMoment| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by
          have := spanUniv_33 v
          exact le_trans this (by norm_num)
      _ = 2 * k := by simp [mul_comm]
  set ξ : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hξ
  have hNNRealIdentity_5 : (ξ : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hξ]
    push_cast
    ring
  have logHeightLeNum := (IsRat.isMaximalIffAlgebraMap w.bGt hVolumeNeTop hLinearIndependentGt).smul w.bGt ξ
  apply rationalPoint_2 _ X₀ hValuationIdentity_3
  refine ⟨ξ • (E.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment, logHeightLeNum.mono ?_ ?_, ?_⟩
  · rw [hNNRealIdentity_5]
    have h1 : ((k : ℝ) * t)⁻¹ * (k * R₀ + |(E.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).firstMoment|) ≤
        ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr zeroLeCardDistinct.le)
    have h2 : ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) = R₀ / t + 2 / t := by
      field_simp
    have h3 : (0 : ℝ) ≤ 3 / t := by positivity
    have h4 : (R₀ : ℝ) / t + o + 5 / t = R₀ / t + 2 / t + (o + 3 / t) := by ring
    rw [h4]
    linarith
  · apply le_of_eq
    rw [hNNRealIdentity_5, div_eq_inv_mul]
  · show dist (ξ • (E.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment)
      (ξ • ((supportMonomialData_2 hν t R₀ z X₀).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment) ≤ o + 10 / t
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
    have hd1Impl := BinaryForms.distBound_11 E (supportMonomialData_2 hν t R₀ z X₀) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) hq0Impl
    have hd2Impl : ∑ v, dist (E.z v) ((supportMonomialData_2 hν t R₀ z X₀).z v) ≤ k * (t * o + 3) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => hDistEqBy_9 v
        _ = k * (t * o + 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hD3EqAdd := L2Filtration.distBound_2 hm (E.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((supportMonomialData_2 hν t R₀ z X₀).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
    have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) = o + 3 / t := by
      field_simp
    have h6Impl : (3 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) ht0Impl.le
    calc (ξ : ℝ) * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) := by
          rw [hNNRealIdentity_5]
          exact mul_le_mul_of_nonneg_left (hD3EqAdd.trans (hd1Impl.trans hd2Impl)) (inv_nonneg.mpr zeroLeCardDistinct.le)
      _ ≤ o + 10 / t := by rw [h5]; linarith

end FamilyOperations

end ArtinLSeries
