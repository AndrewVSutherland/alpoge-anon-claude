module
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DivInvEqMulInvLeOneOfOneLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

private theorem uIdentity_32 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {u : w.A.M.F} {R : ℕ} (hu : StepCondition u (R : ℝ)) :
    u.truncate (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepIdentity]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

private theorem distLeAdd_54 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {u x : w.A.M.F} {R : ℕ} (hu : BinaryForms.IsIntegerStepWithin u R) {e : ℝ}
    (tendstoAtTop_26 : dist u x ≤ e) : dist u (BinaryForms.roundedTruncation R x) ≤ e + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have eRImpl : dist (x.truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R x) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (x.truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist u (x.truncate (R : ℝ≥0)) ≤ e := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul u x
    rw [uIdentity_32 (ZeroFreeHalfPlane.leBotIffLtCeil hu)] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans tendstoAtTop_26
  linarith [dist_triangle u (x.truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R x)]

theorem supportMonomialLeDist_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {x : w.A.M.F} {ρ B o : ℝ} (h : w.IsHomogeneousSubalgebraCondition x ρ B o) {t : ℝ≥0} (ht : 1 ≤ t)
    {R : ℕ} (hR : t * (ρ + o) + 4 ≤ R) :
    ∃ z : w.A.M.F, BinaryForms.IsIntegerStepWithin z R ∧ w.A.IsFiniteStepGenerated z ∧ w.d.D z ≤ t * B ∧ dist z (t • x) ≤ t * o + 4 ∧
      dist z (BinaryForms.roundedTruncation R (t • x)) ≤ 3 * (t * o) + 10 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  obtain ⟨y, hy, hyx⟩ := h
  have ht1Impl : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0Impl : (0 : ℝ) < t := by linarith
  have ho : 0 ≤ o := dist_nonneg.trans hyx
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg ht0Impl.le ho
  have hElimGtFlag : (t : ℝ) * ρ + 2 * 1 ≤ R := by
    have := mul_add (t : ℝ) ρ o
    linarith
  obtain ⟨u, hfin, realInProof_63, hD, hdist, -⟩ := IsRat.inlBound w.bGt (hy.smul w.bGt t) (δ := 1)
    (R' := (R : ℝ)) one_pos hElimGtFlag
  have hz : BinaryForms.IsIntegerStepWithin u R := by
    obtain ⟨hs, hr⟩ := realInProof_63
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R : ℝ) + 1) (by linarith)
  have valuationAlgebraMap_5 : dist u (t • x) ≤ t * o + 2 := by
    have h1 : dist (t • y) (t • x) ≤ t * o := by
      rw [RadialMetricAction.distIdentity]
      exact mul_le_mul_of_nonneg_left hyx t.2
    linarith [dist_triangle u (t • y) (t • x)]
  have hint := distLeAdd_54 hz valuationAlgebraMap_5
  exact ⟨u, hz, hfin, hD, by linarith, by linarith⟩

end ArtinLSeries.BoxTileEstimates.DivInvEqMulInvLeOneOfOneLeTheory
