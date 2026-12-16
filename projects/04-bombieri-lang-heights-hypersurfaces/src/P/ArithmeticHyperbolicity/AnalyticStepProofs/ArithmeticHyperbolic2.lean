import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

private lemma aEMeasurableVolume {s : Set (Space n)} {f : Space n → ℝ} (hs : IsOpen s)
    (hf : UpperSemicontinuousOn f s) : AEMeasurable f (volume.restrict s) := by
  classical
  have hopen : ∀ a : ℝ, IsOpen {x | x ∈ s ∧ f x < a} := by
    intro a
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxa⟩
    have h1 : ∀ᶠ x' in 𝓝[s] x, f x' < a := hf x hx a hxa
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at h1
    filter_upwards [h1, hs.mem_nhds hx] with x' h1 h2 using ⟨h2, h1⟩
  have hm : Measurable (s.piecewise f 0) := by
    refine measurable_of_Iio fun a => ?_
    have : s.piecewise f 0 ⁻¹' Iio a = {x | x ∈ s ∧ f x < a} ∪ (sᶜ ∩ {_x | (0 : ℝ) < a}) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [this]
    exact (hopen a).measurableSet.union (hs.measurableSet.compl.inter (MeasurableSet.const _))
  refine hm.aemeasurable.congr ?_
  exact (ae_restrict_iff' hs.measurableSet).mpr (Eventually.of_forall fun x hx => by simp [Set.piecewise, hx])

private lemma contDiffGtLog_2 : ContDiff ℝ ∞ (fun ξ : Space n => Real.log (1 + detIdentity ξ)) := by
  have h : ContDiff ℝ ∞ (fun ξ : Space n => detIdentity ξ) := by
    unfold detIdentity
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  refine (contDiff_const.add h).log fun ξ => ?_
  have : 0 ≤ detIdentity ξ := Finset.sum_nonneg fun i _ => by positivity
  linarith

private lemma mulIdentity_61 {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (y v : Space n) :
    fderivInProof (fun x => c * f x) y v = c * fderivInProof f y v := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : fderiv ℝ (fun x => c * f x) = fun x => c • fderiv ℝ f x :=
    funext fun x => fderiv_const_smul (hd x) c
  have h2 : fderiv ℝ (fun x => c • fderiv ℝ f x) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (hdd y) c
  unfold fderivInProof
  rw [h1, h2]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma mulGt_48 {Z : UniformlyEncardCondition n} {w : Space n × ℂ → ℝ} (hL : SpaceContDiffAtCondition_2)
    (hw : Z.ExpConditionBallCondition w) {m : ℝ} (hm : 0 < m) : Z.ExpConditionCondition (fun p => m * w p) := by
  intro U t hU
  obtain ⟨hW, hdetImpl⟩ := hw U t hU
  refine ⟨⟨fun x hx y hy => ?_, fun y hy => ?_⟩, fun y hy ψ hψ hmax v => ?_⟩
  · have hlt : w (x, t x) < y / m := by rw [lt_div_iff₀ hm]; linarith
    filter_upwards [hW.1 x hx (y / m) hlt] with x' hx'
    have := (lt_div_iff₀ hm).mp hx'
    linarith
  · obtain ⟨b, hb⟩ := hW.2 y hy
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm.le⟩
  · obtain ⟨r, hr, c, hc, hT⟩ := hdetImpl y hy
    have hψ' : ContDiff ℝ ∞ (fun x => m⁻¹ * ψ x) := contDiff_const.mul hψ
    have hmax' : IsLocalMax ((fun ξ => w (ξ, t ξ)) - fun x => m⁻¹ * ψ x) y := by
      filter_upwards [hmax] with z hz
      simp only [Pi.sub_apply] at hz ⊢
      have e : ∀ x, w (x, t x) - m⁻¹ * ψ x = m⁻¹ * (m * w (x, t x) - ψ x) := fun x => by
        field_simp
      rw [e, e]
      exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hm.le)
    have hD := hT y (mem_ball_self hr) _ hψ' hmax'
    have h2 : ContDiffAt ℝ 2 (fun x => m⁻¹ * ψ x) y := (hψ'.of_le (by simp)).contDiffAt
    have h0 := ((hL n _ y c hc h2 hD).1 v).1
    rw [mulIdentity_61 hψ] at h0
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hm)).mp h0

private lemma closedBallStrictBound_2 {Z : UniformlyEncardCondition n} {w : Space n × ℂ → ℝ} (hw : Z.ExpConditionBallCondition w)
    {U : Set (Space n)} {t : Space n → ℂ} (hU : Z.IsOpenDifferentiableOnCondition U t) {y : Space n} (hy : y ∈ U) :
    ∃ r > 0, ∃ b c : ℝ, 0 < c ∧ closedBall y r ⊆ U ∧ ExpCondition (ball y r) (fun ξ => w (ξ, t ξ)) ∧
      (∀ ξ ∈ ball y r, |w (ξ, t ξ)| ≤ b) ∧ SpaceContDiffCondition_2 (ball y r) c (fun ξ => w (ξ, t ξ)) := by
  obtain ⟨hW, hdetImpl⟩ := hw U t hU
  obtain ⟨r₁, hr₁, c, hc, hT⟩ := hdetImpl y hy
  obtain ⟨b, hb⟩ := hW.2 y hy
  have hupImpl : ∀ᶠ z in 𝓝 y, w (z, t z) < w (y, t y) + 1 := by
    have := hW.1 y hy (w (y, t y) + 1) (by linarith)
    rwa [nhdsWithin_eq_nhds.mpr (hU.1.mem_nhds hy)] at this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hb.and (hupImpl.and (hU.1.mem_nhds hy)))
  set r := min ε r₁ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε r₁; linarith
  have hMinLeRightIdentity_5 : r ≤ r₁ := by have := min_le_right ε r₁; linarith
  have hsub : closedBall y r ⊆ ball y ε := closedBall_subset_ball hrε
  have hbUImpl : ball y r ⊆ U := fun z hz => (hball (hsub (ball_subset_closedBall hz))).2.2
  refine ⟨r, hr0, max |b| (|w (y, t y)| + 1), c, hc, fun z hz => (hball (hsub hz)).2.2,
    ⟨hW.1.mono hbUImpl, fun z hz => hW.2 z (hbUImpl hz)⟩, fun ξ hξ => ?_,
    fun z hz ψ hψ hmax => hT z (ball_subset_ball hMinLeRightIdentity_5 hz) ψ hψ hmax⟩
  obtain ⟨h1, h2, -⟩ := hball (hsub (ball_subset_closedBall hξ))
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := neg_abs_le b
    have := le_max_left |b| (|w (y, t y)| + 1)
    linarith
  · have := le_abs_self (w (y, t y))
    have := le_max_right |b| (|w (y, t y)| + 1)
    linarith

private lemma tendstoDistinctRep (hS : PolynomialMvPolynomialCondition) (Z : UniformlyEncardCondition n) :
    ∃ (U : Set (Space n)) (t : Space n → ℂ) (y : Space n), Z.IsOpenDifferentiableOnCondition U t ∧ y ∈ U := by
  obtain ⟨⟨p, hp⟩, -, logHeightLeFinrank⟩ := hS n 0 0 Z (fun i => i.elim0)
  obtain ⟨a, ha⟩ := logHeightLeFinrank.exists
  obtain ⟨-, -, t, ht, -⟩ := ha p hp
  refine ⟨_, t, p.1, ht, mem_ball_self ?_⟩
  have h1 : 0 < ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ := norm_pos_iff.mpr hp.2
  have h2 : 0 < 2 + detIdentity p.1 := by
    have : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun i _ => by positivity
    linarith
  unfold UniformlyEncardCondition.completionIdentity
  positivity

private lemma linearIndependentMembership_3 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set V) (k : ℕ)
    (h : ∀ d < k, ∀ b : Fin d → V, (∀ j, b j ∈ S) → ∃ s ∈ S, s ∉ Submodule.span ℂ (range b)) :
    ∃ v : Fin k → V, (∀ i, v i ∈ S) ∧ LinearIndependent ℂ v := by
  obtain ⟨b, hbSImpl, hspanImpl, hli⟩ := exists_linearIndependent ℂ S
  suffices he : Nonempty (Fin k ↪ b) by
    obtain ⟨e⟩ := he
    exact ⟨fun i => (e i : V), fun i => hbSImpl (e i).2, hli.comp e e.injective⟩
  by_contra hNeInProof
  have hfin : b.Finite := by
    by_contra hinf
    have : Infinite b := Set.infinite_coe_iff.mpr hinf
    exact hNeInProof ⟨Fin.valEmbedding.trans (Infinite.natEmbedding b)⟩
  have := hfin.fintype
  have hlt : Fintype.card b < k := by
    by_contra hle
    exact hNeInProof ⟨(Fin.castLEEmb (not_lt.mp hle)).trans (Fintype.equivFin b).symm.toEmbedding⟩
  obtain ⟨s, hs, hns⟩ := h _ hlt (fun j => ((Fintype.equivFin b).symm j : V)) (fun j => hbSImpl (Subtype.prop _))
  apply hns
  have hr : range (fun j => ((Fintype.equivFin b).symm j : V)) = b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact Subtype.prop _
    · intro hx
      exact ⟨Fintype.equivFin b ⟨x, hx⟩, by simp⟩
  rw [hr, hspanImpl]
  exact Submodule.subset_span hs

private lemma sumDistinct_6 {d k : ℕ} (hdk : d < k) (A : Fin k → Fin d → ℂ) :
    ∃ c : Fin k → ℂ, c ≠ 0 ∧ ∀ j, ∑ i, c i * A i j = 0 := by
  let f : (Fin k → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun c j => ∑ i, c i * A i j
      map_add' := fun c c' => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hkerImpl : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hdk)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerImpl
  exact ⟨c, hc0, fun j => congrFun (LinearMap.mem_ker.mp hc) j⟩

private lemma eNNRealBound_22 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g r : X → ℂ} {K : ℝ} (hg : AEStronglyMeasurable g μ)
    (hr : AEStronglyMeasurable r μ) (hToNatIdentity : ∀ᵐ x ∂μ, ‖g x‖ ≤ K) (hNormLeK : ∀ᵐ x ∂μ, ‖r x‖ ≤ K)
    (h0 : ∫ x, g x * starRingEnd ℂ (r x) ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (‖g x - r x‖ ^ 2) ∂μ := by
  have hK : ∀ᵐ x ∂μ, ‖g x‖ ≤ K ∧ ‖r x‖ ≤ K := hToNatIdentity.and hNormLeK
  have integrableGt : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hg.norm.pow 2) (K ^ 2) (hToNatIdentity.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have ir : Integrable (fun x => ‖r x‖ ^ 2) μ :=
    Integrable.of_bound (hr.norm.pow 2) (K ^ 2) (hNormLeK.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hIntegrableIdentity_6 : Integrable (fun x => g x * starRingEnd ℂ (r x)) μ :=
    Integrable.of_bound (hg.mul hr.star) (K * K) (hK.mono fun x hx => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul hx.1 hx.2 (norm_nonneg _) ((norm_nonneg _).trans hx.1))
  have hptImpl : ∀ x, ‖g x - r x‖ ^ 2 = ‖g x‖ ^ 2 + ‖r x‖ ^ 2 - 2 * (g x * starRingEnd ℂ (r x)).re := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  have hIntegrableIdentity_5 : Integrable (fun x => (g x * starRingEnd ℂ (r x)).re) μ := hIntegrableIdentity_6.re
  have hreImpl : ∫ x, (g x * starRingEnd ℂ (r x)).re ∂μ = 0 := by
    exact (integral_re hIntegrableIdentity_6).trans (by rw [h0]; simp)
  have hIntegrableEqBy_4 : Integrable (fun x => ‖g x - r x‖ ^ 2) μ := by
    simp_rw [hptImpl]
    exact (integrableGt.add ir).sub (hIntegrableIdentity_5.const_mul 2)
  have hint : ∫ x, ‖g x - r x‖ ^ 2 ∂μ = ∫ x, ‖g x‖ ^ 2 ∂μ + ∫ x, ‖r x‖ ^ 2 ∂μ := by
    have hIntegrableEqIntegrableGt_2 : Integrable (fun x => ‖g x‖ ^ 2 + ‖r x‖ ^ 2) μ := integrableGt.add ir
    simp_rw [hptImpl]
    rw [integral_sub hIntegrableEqIntegrableGt_2 (hIntegrableIdentity_5.const_mul 2), integral_add integrableGt ir, integral_const_mul, hreImpl]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal integrableGt (Eventually.of_forall fun x => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hIntegrableEqBy_4 (Eventually.of_forall fun x => by positivity), hint]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (integral_nonneg fun x => by positivity))

private lemma eNNRealIdentity_9 {B : Set (Space n)} {φ f : Space n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hf : AEMeasurable f (volume.restrict B)) (rEqZero : ∀ ξ, 0 ≤ f ξ) :
    eNNRealLeMetric B f φ = ∫⁻ ξ, ENNReal.ofReal (f ξ)
      ∂((volume.restrict B).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  have hd : AEMeasurable (fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) (volume.restrict B) :=
    (Real.measurable_exp.comp_aemeasurable hφ.neg).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd hf.ennreal_ofReal, eNNRealLeMetric]
  refine lintegral_congr fun ξ => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (rEqZero ξ), mul_comm]

private lemma isFiniteMeasureGtENNReal {y : Space n} {r : ℝ} {φ : Space n → ℝ} {b : ℝ}
    (hφ : ∀ ξ ∈ ball y r, b ≤ φ ξ) :
    IsFiniteMeasure ((volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (-φ ξ)) ∂volume.restrict (ball y r)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-b)) ∂volume.restrict (ball y r) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ξ hξ => ?_))
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hφ ξ hξ)))
    _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

private lemma sumIdentity_385 {k : ℕ} (a : Fin k → ℂ) (h : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  by_cases hj : ∃ j, a j ≠ 0
  · obtain ⟨j, hj⟩ := hj
    have hz : ∀ i, i ≠ j → a i = 0 := fun i hij => (h i j hij).resolve_right hj
    rw [Finset.sum_eq_single j (fun i _ hij => hz i hij) (by simp),
      Finset.sum_eq_single j (fun i _ hij => by simp [hz i hij]) (by simp)]
  · simp only [not_exists, not_not] at hj
    simp [hj]

private lemma eNNRealIdentity_2 {B : Set (Space n)} {k : ℕ} (f : Fin k → Space n → ℝ) (a : Fin k → ℝ) {φ : Space n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (ha : ∀ i, 0 ≤ a i) (rEqZero : ∀ i ξ, 0 ≤ f i ξ)
    (hf : ∀ i, Continuous (f i)) :
    eNNRealLeMetric B (fun ξ => ∑ i, a i * f i ξ) φ = ∑ i, ENNReal.ofReal (a i) * eNNRealLeMetric B (f i) φ := by
  have he : AEMeasurable (fun ξ => Real.exp (-φ ξ)) (volume.restrict B) :=
    Real.measurable_exp.comp_aemeasurable hφ.neg
  unfold eNNRealLeMetric
  have hptImpl : ∀ ξ, ENNReal.ofReal ((∑ i, a i * f i ξ) * Real.exp (-φ ξ)) =
      ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (f i ξ * Real.exp (-φ ξ)) := by
    intro ξ
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (ha i) (rEqZero i ξ)) (Real.exp_pos _).le]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (ha i)]
  simp_rw [hptImpl]
  refine (lintegral_finsetSum' (f := fun i y => ENNReal.ofReal (a i) * ENNReal.ofReal (f i y * Real.exp (-φ y)))
    _ fun i _ => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · exact (((hf i).aemeasurable.mul he).ennreal_ofReal).const_mul _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma sumEqENNReal {B : Set (Space n)} {k : ℕ} {g : Fin k → Space n → ℂ} {φ : Space n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hg : ∀ i, ContDiffHasCompactSupportCondition B (g i))
    (hd : Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) (c : Fin k → ℂ) :
    ContDiffHasCompactSupportCondition B (fun ξ => ∑ i, c i * g i ξ) ∧
    eNNRealLeMetric B (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) φ = ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * eNNRealLeMetric B (fun ξ => ‖g i ξ‖ ^ 2) φ ∧
    eNNRealLeMetric B (fun ξ => detIdentity fun j => fderivInProof_2 (fun z => ∑ i, c i * g i z) ξ (tendstoGtAtTop_3 j)) φ =
      ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * eNNRealLeMetric B (fun ξ => detIdentity fun j => fderivInProof_2 (g i) ξ (tendstoGtAtTop_3 j)) φ := by
  have hout : ∀ ξ i j, i ≠ j → ξ ∉ tsupport (g i) ∨ ξ ∉ tsupport (g j) := by
    intro ξ i j hij
    by_contra hc
    simp only [not_or, not_not] at hc
    exact Set.disjoint_left.mp (hd hij) hc.1 hc.2
  have hdiff : ∀ i ξ, DifferentiableAt ℝ (g i) ξ := fun i ξ =>
    ((hg i).1.differentiable (by simp)) ξ
  have hFderivIdentity_16 : ∀ ξ v, fderivInProof_2 (fun z => ∑ i, c i * g i z) ξ v = ∑ i, c i * fderivInProof_2 (g i) ξ v := by
    intro ξ v
    have hf : fderiv ℝ (fun z => ∑ i, c i * g i z) ξ = ∑ i, c i • fderiv ℝ (g i) ξ := by
      rw [fderiv_fun_sum fun i _ => (hdiff i ξ).const_mul (c i)]
      exact Finset.sum_congr rfl fun i _ => fderiv_const_mul (hdiff i ξ) (c i)
    simp only [fderivInProof_2, hf, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hClosedBall_2 : ∀ i ξ v, ξ ∉ tsupport (g i) → fderivInProof_2 (g i) ξ v = 0 := by
    intro i ξ v hξ
    simp [fderivInProof_2, fderiv_of_notMem_tsupport ℝ hξ]
  have hcont : ∀ i, Continuous (g i) := fun i => (hg i).1.continuous
  have hContinuousEqBy_3 : ∀ i v, Continuous fun ξ => fderivInProof_2 (g i) ξ v := by
    intro i v
    have h1 : Continuous (fderiv ℝ (g i)) := (hg i).1.continuous_fderiv (by simp)
    unfold fderivInProof_2
    fun_prop
  have hsub : tsupport (fun ξ => ∑ i, c i * g i ξ) ⊆ ⋃ i, tsupport (g i) := by
    refine closure_minimal (fun ξ hξ => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ (right_ne_zero_of_mul hi)⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hg i).1
  · exact IsCompact.of_isClosed_subset (isCompact_iUnion fun i => (hg i).2.1) (isClosed_tsupport _) hsub
  · exact hsub.trans (Set.iUnion_subset fun i => (hg i).2.2)
  · have hfunImpl : (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) = fun ξ => ∑ i, ‖c i‖ ^ 2 * ‖g i ξ‖ ^ 2 := by
      funext ξ
      rw [sumIdentity_385]
      · simp [mul_pow]
      · intro i j hij
        rcases hout ξ i j hij with h | h
        · exact Or.inl (by simp [image_eq_zero_of_notMem_tsupport h])
        · exact Or.inr (by simp [image_eq_zero_of_notMem_tsupport h])
    rw [hfunImpl, eNNRealIdentity_2 _ _ hφ (fun i => sq_nonneg _) (fun i ξ => sq_nonneg _)
      (fun i => ((hcont i).norm.pow 2))]
  · have hfunImpl : (fun ξ => detIdentity fun j => fderivInProof_2 (fun z => ∑ i, c i * g i z) ξ (tendstoGtAtTop_3 j)) =
        fun ξ => ∑ i, ‖c i‖ ^ 2 * detIdentity fun j => fderivInProof_2 (g i) ξ (tendstoGtAtTop_3 j) := by
      funext ξ
      simp only [detIdentity, hFderivIdentity_16, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sumIdentity_385]
      · simp [mul_pow]
      · intro i i' hii
        rcases hout ξ i i' hii with h | h
        · exact Or.inl (by simp [hClosedBall_2 i ξ _ h])
        · exact Or.inr (by simp [hClosedBall_2 i' ξ _ h])
    have hcnImpl : ∀ i, Continuous fun ξ => detIdentity fun j => fderivInProof_2 (g i) ξ (tendstoGtAtTop_3 j) := fun i => by
      unfold detIdentity
      exact continuous_finsetSum _ fun j _ => (hContinuousEqBy_3 i _).norm.pow 2
    have hn0Impl : ∀ i ξ, 0 ≤ detIdentity fun j => fderivInProof_2 (g i) ξ (tendstoGtAtTop_3 j) := fun i ξ => by
      unfold detIdentity
      positivity
    rw [hfunImpl, eNNRealIdentity_2 (fun i ξ => detIdentity fun j => fderivInProof_2 (g i) ξ (tendstoGtAtTop_3 j)) (fun i => ‖c i‖ ^ 2) hφ
      (fun i => sq_nonneg _) hn0Impl hcnImpl]

theorem arithmeticHyperbolic_8 : ArithmeticHyperbolicCondition_18 := by
  intro hL hMLeP hEqInProof_38 hS hCLeH_2 n Z w hn hw
  obtain ⟨a, ha⟩ := hCLeH_2 n Z
  refine ⟨a, fun C => ?_⟩
  obtain ⟨U, t, y, hU, hy⟩ := tendstoDistinctRep hS Z
  obtain ⟨r, hr, b, c, hc, unitInProof_4, hwr, hbrImpl, hdr⟩ := closedBallStrictBound_2 hw hU hy
  obtain ⟨EqvSymCondition, hAEMeasurable⟩ := ha U t y r hU unitInProof_4
  obtain ⟨τ, hτ, logHeightLeFinrank⟩ := hEqInProof_38 n y r (fun ξ => w (ξ, t ξ)) (fun ξ => Real.log (1 + detIdentity ξ))
    contDiffGtLog_2 (hMLeP n y r b c _ hn hr hc hwr hbrImpl hdr) (C + 2 * EqvSymCondition)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [logHeightLeFinrank, eventually_ge_atTop 1] with m filterUpwardsEventuallyGeAtTop_3 hm1
  obtain ⟨k, g, hk, hgt, hgd, hgm⟩ := filterUpwardsEventuallyGeAtTop_3
  have hm : (0 : ℝ) < m := by exact_mod_cast hm1
  have hInrIdentity_2 : 0 < τ * m := mul_pos hτ.1 hm
  set φ : Space n → ℝ := fun ξ => m * w (ξ, t ξ) + τ * m * Real.log (1 + detIdentity ξ) with hφ
  have hCompDerIdentity : (m : ℝ) • ((fun ξ => w (ξ, t ξ)) + τ • fun ξ => Real.log (1 + detIdentity ξ)) = φ := by
    funext ξ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hφ]; ring
  simp only [hCompDerIdentity] at hgm
  have measurableInProof_43 : AEMeasurable φ (volume.restrict (ball y r)) :=
    ((aEMeasurableVolume isOpen_ball hwr.1).const_mul _).add
      (contDiffGtLog_2.continuous.aemeasurable.const_mul _)
  have startInProof : ∀ ξ ∈ ball y r, -(m * b) ≤ φ ξ := by
    intro ξ hξ
    have h1 := (abs_le.mp (hbrImpl ξ hξ)).1
    have h0 : 0 ≤ detIdentity ξ := Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ τ * m * Real.log (1 + detIdentity ξ) := mul_nonneg hInrIdentity_2.le (Real.log_nonneg (by linarith))
    simp only [hφ]; nlinarith
  set μ := (volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ)) with hμ
  have : IsFiniteMeasure μ := isFiniteMeasureGtENNReal startInProof
  have hac : μ ≪ volume.restrict (ball y r) := withDensity_absolutelyContinuous _ _
  have hint : ∀ f : Space n → ℂ, ContinuousOn f (ball y r) → (∃ K, ∀ ξ ∈ ball y r, ‖f ξ‖ ≤ K) →
      Integrable f μ := by
    rintro f hf ⟨K, hK⟩
    exact Integrable.of_bound ((hf.aestronglyMeasurable measurableSet_ball).mono_ac hac) K
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball hK))
  have hball : ball y r ⊆ U := ball_subset_closedBall.trans unitInProof_4
  have hbnd : ∀ h, Z.DifferentiableOnCondition h → ContinuousOn (fun ξ => h (ξ, t ξ)) (ball y r) ∧
      ∃ K, ∀ ξ ∈ ball y r, ‖h (ξ, t ξ)‖ ≤ K := by
    intro h hh
    obtain ⟨K, hK⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn ((hh U t hU).continuousOn.mono unitInProof_4)
    exact ⟨(hh U t hU).continuousOn.mono hball, K, fun ξ hξ => hK ξ (ball_subset_closedBall hξ)⟩
  have hgcImpl : ∀ i, Continuous (g i) := fun i => (hgt i).1.1.continuous
  have hgb : ∀ i, ∃ K, ∀ ξ, ‖g i ξ‖ ≤ K := fun i => (hgcImpl i).bounded_above_of_compact_support (hgt i).1.2.1
  set P : (Space n × ℂ → ℂ) → Prop := fun h => Z.DifferentiableOnCondition h ∧
    Z.NNRealCompletionIdentityCondition a (fun p => m * w p + τ * m * Real.log (1 + detIdentity p.1)) h with hP
  let res : (Space n × ℂ → ℂ) → (Z.pts → ℂ) := fun h p => h p
  have key : ∀ d < k, ∀ v : Fin d → (Z.pts → ℂ), (∀ j, v j ∈ res '' {h | P h}) →
      ∃ s ∈ res '' {h | P h}, s ∉ Submodule.span ℂ (range v) := by
    intro d hdk v hvImpl
    choose h' hh' hv' using hvImpl
    have hprodImpl : ∀ i j, Integrable (fun ξ => g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) μ := by
      intro i j
      obtain ⟨K1, hK1⟩ := hgb i
      obtain ⟨hcj, K2, hK2⟩ := hbnd (h' j) (hh' j).1
      refine hint _ ((hgcImpl i).continuousOn.mul (Complex.continuous_conj.comp_continuousOn hcj)) ⟨K1 * K2, ?_⟩
      intro ξ hξ
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hK1 ξ) (hK2 ξ hξ) (norm_nonneg _) ((norm_nonneg _).trans (hK1 ξ))
    obtain ⟨cf, hMinPosIdentity, hcf⟩ := sumDistinct_6 hdk
      (fun i j => ∫ ξ, g i ξ * starRingEnd ℂ (h' j (ξ, t ξ)) ∂μ)
    obtain ⟨evalRingHomInProof_6, monicInProof_33, differentiableAtInProof_33⟩ := sumEqENNReal measurableInProof_43 (fun i => (hgt i).1) hgd cf
    set G : Space n → ℂ := fun ξ => ∑ i, cf i * g i ξ with hG
    obtain ⟨h0, listHeightLog, hSqrtEqMulNonneg, hest⟩ := hAEMeasurable (fun p => (m : ℝ) * w p) (τ * m) G
      (mulGt_48 hL hw hm) hInrIdentity_2 evalRingHomInProof_6
    refine ⟨res h0, ⟨h0, ⟨listHeightLog, hSqrtEqMulNonneg⟩, rfl⟩, fun hmem => ?_⟩
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    simp only [← hv'] at he
    have hCombIdentity : ∀ ξ ∈ ball y r, h0 (ξ, t ξ) = ∑ j, e j * h' j (ξ, t ξ) := by
      intro ξ hξ
      have hp : (ξ, t ξ) ∈ Z.pts := hU.2.2 ξ (hball hξ)
      have := congrFun he ⟨_, hp⟩
      simpa [res] using this.symm
    have hYIdentity_2 : ∫ ξ, G ξ * starRingEnd ℂ (h0 (ξ, t ξ)) ∂μ = 0 := by
      have hae : (fun ξ => G ξ * starRingEnd ℂ (h0 (ξ, t ξ))) =ᵐ[μ]
          fun ξ => ∑ j, starRingEnd ℂ (e j) * ∑ i, cf i * (g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) := by
        refine hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ => ?_)
        simp only [hG, hCombIdentity ξ hξ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [integral_congr_ae hae, integral_finsetSum _ fun j _ =>
        (integrable_finsetSum _ fun i _ => (hprodImpl i j).const_mul _).const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hprodImpl i j).const_mul _]
      simp only [integral_const_mul]
      rw [hcf j, mul_zero]
    obtain ⟨rangeCondition_9, K0, hK0⟩ := hbnd h0 listHeightLog
    obtain ⟨IdealValuationSubringCondition_2, hKG⟩ := evalRingHomInProof_6.1.continuous.bounded_above_of_compact_support evalRingHomInProof_6.2.1
    have hMaxIdentity_33 := eNNRealBound_22 (μ := μ) (K := max IdealValuationSubringCondition_2 K0)
      evalRingHomInProof_6.1.continuous.aestronglyMeasurable ((rangeCondition_9.aestronglyMeasurable measurableSet_ball).mono_ac hac)
      (Eventually.of_forall fun ξ => (hKG ξ).trans (le_max_left _ _))
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ =>
        (hK0 ξ hξ).trans (le_max_right _ _))) hYIdentity_2
    have hAEMeasurableIdentity : AEMeasurable (fun ξ => ‖G ξ‖ ^ 2) (volume.restrict (ball y r)) :=
      (evalRingHomInProof_6.1.continuous.norm.pow 2).aemeasurable
    have hBallBound_2 : eNNRealLeMetric (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≤
        eNNRealLeMetric (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ := by
      rw [eNNRealIdentity_9 measurableInProof_43 hAEMeasurableIdentity (fun _ => by positivity),
        eNNRealIdentity_9 measurableInProof_43 (f := fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2)
          (((evalRingHomInProof_6.1.continuous.continuousOn.sub rangeCondition_9).norm.pow 2).aestronglyMeasurable
            measurableSet_ball).aemeasurable (fun _ => by positivity)]
      exact hMaxIdentity_33
    have hENNRealBound_2 : ENNReal.ofReal (τ * m) * eNNRealLeMetric (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ ≤
        EqvSymCondition * eNNRealLeMetric (ball y r) (fun ξ => detIdentity fun j => fderivInProof_2 G ξ (tendstoGtAtTop_3 j)) φ := hest
    have hpk : ((C + 2 * EqvSymCondition : NNReal) : ENNReal) * eNNRealLeMetric (ball y r) (fun ξ => detIdentity fun j => fderivInProof_2 G ξ (tendstoGtAtTop_3 j)) φ ≤
        ENNReal.ofReal (τ * m) * eNNRealLeMetric (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ := by
      rw [differentiableAtInProof_33, monicInProof_33, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (τ * m))]
      exact mul_le_mul_of_nonneg_left (hgm i).le (by positivity)
    obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.mp hMinPosIdentity
    have hRangeNonneg : eNNRealLeMetric (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ 0 := by
      rw [monicInProof_33]
      refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i0)))
      refine ENNReal.mul_pos (by simpa using hi0Impl) fun h => ?_
      have := (hgm i0)
      rw [h, mul_zero] at this
      exact (ENNReal.not_lt_zero this)
    have hBallNeTop : eNNRealLeMetric (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ ⊤ := by
      rw [eNNRealIdentity_9 measurableInProof_43 hAEMeasurableIdentity (fun _ => by positivity)]
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hKG ξ) 2)) ?_)
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
    set x := ENNReal.ofReal (τ * m) * eNNRealLeMetric (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ with hx
    have hx0 : x ≠ 0 := mul_ne_zero (by simpa using hInrIdentity_2) hRangeNonneg
    have hxtop : x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBallNeTop
    have hchain : 2 * x ≤ x := by
      calc 2 * x ≤ 2 * (ENNReal.ofReal (τ * m) * eNNRealLeMetric (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ) := by
            gcongr; exact mul_le_mul_of_nonneg_left hBallBound_2 (by positivity)
        _ ≤ 2 * (EqvSymCondition * eNNRealLeMetric (ball y r) (fun ξ => detIdentity fun j => fderivInProof_2 G ξ (tendstoGtAtTop_3 j)) φ) := by gcongr
        _ ≤ ((C + 2 * EqvSymCondition : NNReal) : ENNReal) * eNNRealLeMetric (ball y r) (fun ξ => detIdentity fun j => fderivInProof_2 G ξ (tendstoGtAtTop_3 j)) φ := by
            rw [← mul_assoc]; gcongr; push_cast; exact le_add_self
        _ ≤ x := hpk
    rw [two_mul] at hchain
    exact (not_le.mpr (ENNReal.lt_add_right hxtop hx0)) hchain
  obtain ⟨v, hvSImpl, hLinearIndependentEqMatrix⟩ := linearIndependentMembership_3 (res '' {h | P h}) k key
  choose h hh hres using hvSImpl
  refine ⟨k, h, le_trans ?_ hk, fun i => hh i, fun cc hcc => ?_⟩
  · have : (0 : ℝ) ≤ τ * m ^ n := by have := hτ.1; positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add) this
  · have := Fintype.linearIndependent_iff.mp hLinearIndependentEqMatrix cc (by
      funext p
      simp only [← hres, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hcc p p.2)
    exact funext this

end Arithmetic.Hyperbolic
