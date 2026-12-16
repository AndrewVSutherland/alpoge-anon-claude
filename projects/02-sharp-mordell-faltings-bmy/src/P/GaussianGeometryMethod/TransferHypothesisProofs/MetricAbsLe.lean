import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework RadialMetricAction

theorem hyHR : HeightTransferCondition_26 := by
  intro parInProof_21 hTr hEvalGtElim A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := parInProof_21 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.cardInProof_4 (L.and (L.and hR hR') (hTr S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.resInProof P y) (S.mvPolynomialEqAeval w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.resInProof P y') (S.mvPolynomialEqAeval w b P E) ≤ e' := h2.2 E hE
  have heImpl : 0 ≤ e' := dist_nonneg.trans d2
  have hL := hEvalGtElim S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, charZeroSubEqZero, hgam⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.finrankBound P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have hENNRealGt : ArithmeticProofFramework.totalRank ((A.finrankBound P).M.Sub Unit) = 1 := (A.finrankBound P).mass
  have sqrtLog_7 : |radius y - valuationLtOne S a 0| ≤ e := by
    rw [← A.resIdentity_3 P y, ← hna]
    exact (key _ _).trans d1
  have spanUniv_33 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.mvPolynomialEqAeval w u P E).firstMoment = 0 →
      dist (A.resInProof P x) (S.mvPolynomialEqAeval w u P E) ≤ c → |x.firstMoment| ≤ c := fun x c u hu hx => by
    have t := L2Filtration.subLeDist_2 hENNRealGt (A.resInProof P x) (S.mvPolynomialEqAeval w u P E)
    rw [A.resIdentity_2, hu, sub_zero] at t
    exact t.trans hx
  have hymImpl := spanUniv_33 y e a charZeroSubEqZero d1
  have hMIdentity_2 := spanUniv_33 y' e' b hmb d2
  have evalBoundInProof : dist (A.resInProof P y) (A.resInProof P y') ≤ dist y y' := by
    simpa using (A.distBound_3 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, sqrtLog_7, hymImpl⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.resInProof P y) (A.resInProof P y') (S.mvPolynomialEqAeval w a P E) (S.mvPolynomialEqAeval w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have hMatrixBoundIdentity_2 := A.matrixBound_4 P y y'
    rw [L2Filtration.matrixIdentity_23 (show ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric), ← hgam]
    have i1Impl := matrixLeDist_2 (A.resInProof P y) (A.resInProof P y') (S.mvPolynomialEqAeval w b P E)
    have i2Impl := matrixLeDist_2 (S.mvPolynomialEqAeval w b P E) (A.resInProof P y) (S.mvPolynomialEqAeval w a P E)
    rw [matrixIdentity (S.mvPolynomialEqAeval w b P E) (A.resInProof P y), matrixIdentity (S.mvPolynomialEqAeval w b P E) (S.mvPolynomialEqAeval w a P E), hnb] at i2Impl
    rw [A.resIdentity_3] at i1Impl
    have hg : 0 ≤ valuationLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.resInProof P y') (S.mvPolynomialEqAeval w b P E) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valueNonneg _)
    have prodEqMul : valuationLtOne S b 0 * dist (A.resInProof P y) (S.mvPolynomialEqAeval w a P E) ≤ e * valuationLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have maxLeMaxRightMap : e' * radius y ≤ e' * (valuationLtOne S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 sqrtLog_7).2]) heImpl
    have hprodImpl : |y.firstMoment * y'.firstMoment| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul hymImpl hMIdentity_2 (abs_nonneg _) ((abs_nonneg _).trans hymImpl)
    have j1Impl := abs_le.1 i1Impl
    have j2Impl := abs_le.1 i2Impl
    have hValuationSubringGtPowerSeries := abs_le.1 hprodImpl
    rw [abs_le]
    constructor <;> nlinarith [j1Impl.1, j1Impl.2, j2Impl.1, j2Impl.2, hValuationSubringGtPowerSeries.1, hValuationSubringGtPowerSeries.2]
  · have hc : A.resInProof P y.shiftByNegFirstMoment = (A.resInProof P y).shiftByNegFirstMoment := by
      rw [show y.shiftByNegFirstMoment = y.shift (-y.firstMoment) from rfl, A.resIdentity_9, ← A.resIdentity_2 P y]
      rfl
    have hz : (S.mvPolynomialEqAeval w a P E).shiftByNegFirstMoment = S.mvPolynomialEqAeval w a P E := by
      rw [show (S.mvPolynomialEqAeval w a P E).shiftByNegFirstMoment = (S.mvPolynomialEqAeval w a P E).shift (-(S.mvPolynomialEqAeval w a P E).firstMoment) from rfl, charZeroSubEqZero,
        neg_zero]
      simp
    rw [← A.resIdentity_3 P y.shiftByNegFirstMoment, hc, ← hna, ← hz]
    exact (key _ _).trans ((L2Filtration.distBound_2 hENNRealGt _ _).trans d1)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
