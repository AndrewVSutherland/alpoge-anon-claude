module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.RationalPointApproximation.BoxShearEstimates.PowBound
public import P.RationalPointApproximation.RationalPointSteps.OnePoint
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.DivLeDivIffDistTriangleTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem stepIdentityStepBoundGe {A : ArithmeticGaussianGeometry} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : StepCondition u (R / t)) : (t • u).truncate (R : ℝ≥0) = t • u := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepIdentity, L2Filtration.stepBoundInProof (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ ht0Impl, neg_mul, div_mul_cancel₀ _ ht0Impl.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) ht0Impl

theorem distLeMul_97 {A : ArithmeticGaussianGeometry} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : StepCondition u (R / t)) (hud : dist u x ≤ o) : dist ((t • x).truncate (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).truncate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [stepIdentityStepBoundGe ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle ((t • x).truncate (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (t • u) (t • x)]

theorem distLeOne {A : ArithmeticGaussianGeometry} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : StepCondition u (R / t)) (hud : dist u x ≤ o) :
    dist (BinaryForms.roundedTruncation R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : totalRank (A.M.Sub Unit) = 1 := subEqOne A
  have eRImpl : dist ((t • x).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • x)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • x).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 := distLeMul_97 ht hu hud
  have h3 := dist_triangle (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0)) (t • x)
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0))]

theorem sigmaLeDist (w : ZeroFreeHalfPlane.PairMemDomUpperData) {x u : w.A.M.F} (hx0 : x.firstMoment = 0) {t : ℝ≥0} (ht : 0 < t)
    {R : ℕ} {o e G D : ℝ} (hu : StepCondition u (R / t)) (hud : dist u x ≤ o) (ha : w.IsHomogeneousSubalgebraCondition x G D e) :
    ∃ sigmaInProof : w.A.M.F, w.A.IsFiniteStepGenerated sigmaInProof ∧ BinaryForms.IsIntegerStepWithin sigmaInProof (2 * R + 2) ∧ w.d.D sigmaInProof ≤ t * D ∧
      dist sigmaInProof (t • x) ≤ 2 + 2 * (t * e) + 4 * (t * o) := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  obtain ⟨a, haR, hae⟩ := ha
  have addBoundCls := IsRat.smul w.bGt haR t
  have hc := IsRat.inlConditionLeDist w.bGt addBoundCls (R : ℝ≥0)
  set y := (t • a).truncate (R : ℝ≥0) with hy
  have hByIdentity_218 : |y.firstMoment| ≤ R := by
    have h1 := L2Filtration.sqEqSqValueNonnegLe hm y
    have h2 := L2Filtration.LowStepFtopData.filterLeB (L2Filtration.lowIteEqLeft (t • a) (R : ℝ≥0)) (by positivity) hm.le
    simp only [NNReal.coe_natCast] at h2
    linarith
  have hc' : IsRat w.d y.shiftByNegFirstMoment (2 * R) (t * D) := hc.mono (by simp only [NNReal.coe_natCast]; linarith)
    (by simp)
  obtain ⟨sigmaInProof, hRangeEqRangeStep, sigmaInProof_7, hDerivativeEqPos, sigmaInProof_6, -⟩ :=
    IsRat.inlBound w.bGt hc' (δ := 1) (R' := ((2 * R + 2 : ℕ) : ℝ)) one_pos (by push_cast; linarith)
  have hint : BinaryForms.IsIntegerStepWithin sigmaInProof (2 * R + 2) := by
    obtain ⟨hs, hr⟩ := sigmaInProof_7
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 (((2 * R + 2 : ℕ) : ℝ) + 1) (by linarith)
  refine ⟨sigmaInProof, hRangeEqRangeStep, hint, hDerivativeEqPos, ?_⟩
  have hyx : dist y (t • x) ≤ t * e + 2 * (t * o) := by
    have h1 : dist y ((t • x).truncate (R : ℝ≥0)) ≤ dist (t • a) (t • x) :=
      by simpa using (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • a) (t • x)
    have h2 : dist (t • a) (t • x) ≤ t * e := by
      rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
      exact mul_le_mul_of_nonneg_left hae t.2
    have h3 := distLeMul_97 ht hu hud
    linarith [dist_triangle y ((t • x).truncate (R : ℝ≥0)) (t • x)]
  have hMulIdentityIdentity_3 : (t • x).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hx0, mul_zero]
  have hyc : dist y y.shiftByNegFirstMoment ≤ |y.firstMoment| := by
    have h1 := L2Filtration.distIdentity_12 hm y y.shiftByNegFirstMoment
    rw [L2Filtration.midEq hm, L2Filtration.valueEqZero_13 hm, dist_self, sub_zero] at h1
    have h2 : dist y y.shiftByNegFirstMoment ^ 2 ≤ |y.firstMoment| ^ 2 := by rw [h1, sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 h2
  have hymImpl : |y.firstMoment| ≤ dist y (t • x) := by
    have := L2Filtration.subLeDist_2 hm y (t • x)
    rwa [hMulIdentityIdentity_3, sub_zero] at this
  have := dist_triangle sigmaInProof y.shiftByNegFirstMoment (t • x)
  have := dist_triangle y.shiftByNegFirstMoment y (t • x)
  linarith [dist_comm y y.shiftByNegFirstMoment]

end ArtinLSeries.DivLeDivIffDistTriangleTheory
