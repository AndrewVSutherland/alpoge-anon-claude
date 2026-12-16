import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.Aeval
import P.EllipticTranscendence.UnlikelyIntersections.PowDistinct
import P.EllipticTranscendence.UnlikelyIntersections.RangeMvPolynomial
import P.EllipticTranscendence.PeriodLattices.SpecialLinearGroupWithBot

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.A

open Filter Topology MvPolynomial UnlikelyIntersections

theorem bindEqAdd (y : Fin 4 → ℂ) (hQ : y 2 ≠ 0) (hR : y 3 ≠ 0) (h : y 2 ^ 3 ≠ y 3 ^ 2) :
    ∃ (z : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (a b c d : ℂ), Y (y 0) = y ∧ a * d - b * c ≠ 0 ∧ ∀ᶠ T in 𝓝 (y 0),
      0 < (z T).im ∧ DifferentiableAt ℂ z T ∧ (∀ e, HasDerivAt (fun u => Y u e) (zMod_7 (Y T) e) T) ∧ Y T 0 = T ∧
      upperHalfPlaneOfComplex (z T) = 1728 * Y T 2 ^ 3 / (Y T 2 ^ 3 - Y T 3 ^ 2) ∧ c * z T + d ≠ 0 ∧ T * (c * z T + d) = a * z T + b := by
  obtain ⟨τ, hτ⟩ := JInvariantUnlikelyIntersections.J.symOfApply (1728 * y 2 ^ 3 / (y 2 ^ 3 - y 3 ^ 2))
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  obtain ⟨j1Impl, j2Impl⟩ := powDistinct_4 hp
  rw [show upperHalfPlaneOfComplex τ = _ from (dif_pos hp).trans hτ, div_eq_div_iff (sub_ne_zero.2 h) j1Impl] at j2Impl
  generalize (τ : ℂ) = p at hp j1Impl j2Impl
  have hValuationSubringGtPowerSeries : y 2 ^ 3 * eisensteinSeriesUpperHalfPlane p 3 ^ 2 = y 3 ^ 2 * eisensteinSeriesUpperHalfPlane p 2 ^ 3 := by linear_combination (-1 / 1728) * j2Impl
  have h6Impl : eisensteinSeriesUpperHalfPlane p 3 ≠ 0 := fun h0 => j1Impl (by
    rw [h0, zero_pow two_ne_zero, mul_zero] at hValuationSubringGtPowerSeries
    rw [h0, (mul_eq_zero.1 hValuationSubringGtPowerSeries.symm).resolve_left (pow_ne_zero _ hR)]; simp)
  have h4 : eisensteinSeriesUpperHalfPlane p 2 ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 3 hQ) (pow_ne_zero 2 h6Impl) (by rw [hValuationSubringGtPowerSeries, h0]; simp)
  obtain ⟨w, finsuppStrictBound, w2Impl, submoduleExpSym⟩ : ∃ w : ℂ, w ≠ 0 ∧ w ^ 2 * eisensteinSeriesUpperHalfPlane p 2 = y 2 ∧ w ^ 3 * eisensteinSeriesUpperHalfPlane p 3 = y 3 := by
    refine ⟨y 3 * eisensteinSeriesUpperHalfPlane p 2 / (y 2 * eisensteinSeriesUpperHalfPlane p 3), div_ne_zero (mul_ne_zero hR h4) (mul_ne_zero hQ h6Impl), ?_, ?_⟩
    · field_simp
      linear_combination -hValuationSubringGtPowerSeries
    · field_simp
      linear_combination -hValuationSubringGtPowerSeries
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = 2 * Real.pi * Complex.I / 12 := ⟨_, rfl⟩
  have padicAlgCl_21 : κ ≠ 0 := by simp [hκ]
  obtain ⟨e, he⟩ : ∃ e, e = y 1 - w * eisensteinSeriesUpperHalfPlane p 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun T => (1 - e * (T - y 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ → ℂ, z = fun T => p + w / κ * ((T - y 0) * ρ T) := ⟨_, rfl⟩
  have ackBound_4 : ρ (y 0) = 1 := by simp [hρ]
  have z0 : z (y 0) = p := by simp [hz]
  have h1 : ∀ᶠ T in 𝓝 (y 0), ρ T * (1 - e * (T - y 0)) = 1 ∧ HasDerivAt ρ (e * ρ T ^ 2) T ∧
      HasDerivAt z (w / κ * ρ T ^ 2) T := by
    filter_upwards [(show ContinuousAt (fun T => 1 - e * (T - y 0)) (y 0) by fun_prop).eventually_ne
      (y := 0) (by simp)] with T hT
    have k1Impl : ρ T * (1 - e * (T - y 0)) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hT
    have k2Impl : HasDerivAt ρ (e * ρ T ^ 2) T := by
      rw [hρ]
      refine (((((hasDerivAt_id' T).sub_const (y 0)).const_mul e).const_sub 1).fun_inv hT).congr_deriv ?_
      field_simp
    refine ⟨k1Impl, k2Impl, ?_⟩
    rw [hz]
    refine (((((hasDerivAt_id' T).sub_const (y 0)).fun_mul k2Impl).const_mul (w / κ)).const_add p).congr_deriv ?_
    linear_combination (-(w / κ) * ρ T) * k1Impl
  refine ⟨z, fun T => ![T, w * ρ T ^ 2 * eisensteinSeriesUpperHalfPlane (z T) 1 + e * ρ T, (w * ρ T ^ 2) ^ 2 * eisensteinSeriesUpperHalfPlane (z T) 2,
    (w * ρ T ^ 2) ^ 3 * eisensteinSeriesUpperHalfPlane (z T) 3], κ * (1 + e * y 0), y 0 * w - κ * p * (1 + e * y 0), e * κ, w - e * κ * p,
    funext fun i => by fin_cases i <;> simp [ackBound_4, z0, he, w2Impl, submoduleExpSym], fun h0 => mul_ne_zero padicAlgCl_21 finsuppStrictBound (by
      linear_combination h0), ?_⟩
  filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.eventually
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show 0 < (z _).im from z0 ▸ hp))] with T ⟨k1Impl, k2Impl, k3⟩ k4
  have k5 : ∀ i, HasDerivAt (fun u => eisensteinSeriesUpperHalfPlane (z u) i) (zMod_7 (eisensteinSeriesUpperHalfPlane (z T)) i * (w * ρ T ^ 2)) T := fun i =>
    ((hasDerivAtGtZMod k4 i).comp T k3).congr_deriv (by rw [← hκ]; field_simp)
  have k6 := (k2Impl.fun_pow 2).const_mul w
  have frameInProof_6 : w * ρ T ≠ 0 := mul_ne_zero finsuppStrictBound (left_ne_zero_of_mul_eq_one k1Impl)
  have frameInProof_7 : κ * (z T - p) = w * ((T - y 0) * ρ T) := by rw [hz]; field_simp; ring
  refine ⟨k4, k3.differentiableAt, fun i => ?_, rfl, ?_, fun h0 => frameInProof_6 ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_id' T
    · exact ((k6.fun_mul (k5 1)).fun_add (k2Impl.const_mul e)).congr_deriv (by simp [zMod_7]; ring)
    · exact ((k6.fun_pow 2).fun_mul (k5 2)).congr_deriv (by simp [zMod_7]; ring)
    · exact ((k6.fun_pow 3).fun_mul (k5 3)).congr_deriv (by simp [zMod_7]; ring)
  · have frameInProof_21 := mul_ne_zero frameInProof_6 (left_ne_zero_of_mul_eq_one k1Impl)
    rw [(powDistinct_4 k4).2, ← mul_div_mul_left _ _ (pow_ne_zero 6 frameInProof_21)]
    congr 1 <;> simp <;> ring
  · linear_combination h0 - e * frameInProof_7 + w * k1Impl
  · linear_combination (e * T - 1 - e * y 0) * frameInProof_7 - w * (T - y 0) * k1Impl

theorem algebraMapInProof_7 (a b c d : Fin 2 → ℂ) (h : ∀ i, a i * d i - b i * c i ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    ∃ H' : MvPolynomial (Fin 2) ℂ, H' ≠ 0 ∧ ∀ z T : Fin 2 → ℂ, (∀ i, T i * (c i * z i + d i) = a i * z i + b i) →
      eval T H = 0 → eval z H' = 0 := by
  have key : ∀ H : MvPolynomial (Fin 2) ℂ, ∃ (n : ℕ) (H' : MvPolynomial (Fin 2) ℂ), ∀ z T : Fin 2 → ℂ,
      (∀ i, T i * (c i * z i + d i) = a i * z i + b i) → eval z H' = (∏ i, (c i * z i + d i)) ^ n * eval T H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C u => exact ⟨0, C u, by simp⟩
    | add p q hp hq =>
      obtain ⟨n, p', hp⟩ := hp
      obtain ⟨m, q', hq⟩ := hq
      refine ⟨n + m, p' * (∏ i, (C (c i) * X i + C (d i))) ^ m + q' * (∏ i, (C (c i) * X i + C (d i))) ^ n,
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_pow, map_prod, eval_C, eval_X, hp z T e, hq z T e]
      ring
    | mul_X p k hp =>
      obtain ⟨n, p', hp⟩ := hp
      refine ⟨n + 1, p' * ((C (a k) * X k + C (b k)) * ∏ i ∈ Finset.univ.erase k, (C (c i) * X i + C (d i))),
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_prod, eval_C, eval_X, hp z T e, ← e k]
      rw [mul_assoc (T k), Finset.mul_prod_erase _ (fun i => c i * z i + d i) (Finset.mem_univ k)]
      ring
  obtain ⟨n, H', k⟩ := key H
  refine ⟨H', fun h0 => hH (funext_set (fun i => {a i / c i}ᶜ)
    (fun i => (Set.finite_singleton _).infinite_compl) fun T hT => ?_), fun z T e h0 => by rw [k z T e, h0, mul_zero]⟩
  have h1 : ∀ i, a i - c i * T i ≠ 0 := fun i h2 => by
    by_cases hc : c i = 0
    · exact h i (by linear_combination d i * h2 + (d i * T i - b i) * hc)
    · exact hT i trivial (by rw [Set.mem_singleton_iff, eq_div_iff hc]; linear_combination -h2)
  have h2 := k (fun i => (d i * T i - b i) / (a i - c i * T i)) T fun i => by
    linear_combination -div_mul_cancel₀ (d i * T i - b i) (h1 i)
  rw [h0, map_zero] at h2
  refine ((mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ h3 => h i ?_))).trans
    (map_zero _).symm
  linear_combination (a i - c i * T i) * h3 - c i * div_mul_cancel₀ (d i * T i - b i) (h1 i)

theorem existsTotalDegree (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C)
    (h : ∀ i, D (t i) ≠ 0 ∧ SubalgebraInsertCondition_2 D (t i) (P i) (Q i) (R i)) (h1 : D (t 0) = 1) (hH : H ≠ 0) (hG : G ≠ 0)
    (matrixInProof_38 : aeval t H = 0) (StdIsUnitSepData : aeval (jInvariant Q R) G = 0) : ∃ N ≤ G.totalDegree, JInvariantUnlikelyIntersections.DiscriminantCondition N (jInvariant Q R 0) (jInvariant Q R 1) := by
  have ind : AlgebraicIndependent C fun i : ({0} : Finset (Fin 2)) => t i :=
    nontrivialTensorProduct _ Empty.elim (fun a => a.elim) algebraicIndependent_empty_type fun F hF i _ => by
      have := aevalIdentity_297 D (fun i : ({0} : Finset (Fin 2)) => t i) F
      rw [hF, map_zero, Fintype.sum_subsingleton _ i] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (h i).1
  have dep : ¬ AlgebraicIndependent C t := fun hi => hH (algebraicIndependent_iff.1 hi H matrixInProof_38)
  obtain ⟨F, subfieldInProof_4, hcoordEach⟩ : ∃ F : MvPolynomial (Fin 2) C, aeval t F = 0 ∧ aeval t (pderiv 1 F) ≠ 0 := by
    by_contra! hc
    refine dep (nontrivialTensorProduct t _ Subtype.val_injective ind fun F hF i hi => ?_)
    fin_cases i
    · exact absurd ⟨⟨0, by simp⟩, rfl⟩ hi
    · exact hc F hF
  obtain ⟨θ, hEMembership_2, hStarIdentity, valuationSubringInProof_117⟩ := aevalEqZero_7 t {0} ind (fun i => by
    fin_cases i
    · exact isAlgebraic_algebraMap (⟨t 0, IntermediateField.subset_adjoin _ _ ⟨⟨0, by simp⟩, rfl⟩⟩ :
        IntermediateField.adjoin C (Set.range fun i : ({0} : Finset (Fin 2)) => t i))
    · refine IntermediateField.isAlgebraic_adjoin_iff.2 (by_contra fun ht => dep ?_)
      convert ((ind.option_iff_transcendental (t 1)).2 ht).comp ![some ⟨0, by simp⟩, none] (by decide) using 1
      exact funext fun k => by fin_cases k <;> rfl) (fun i u => t i + u) fun i => ⟨by fun_prop, by simp⟩
  have hQ : ∀ i, Q i ≠ 0 := fun i h0 => by
    obtain ⟨a, b, -, c, -⟩ := h i
    rw [h0] at b c
    rw [map_zero, zero_eq_mul, or_iff_right a] at c
    exact b (by rw [show R i = 0 by linear_combination (-1 / 4) * c]; simp)
  have hR : ∀ i, R i ≠ 0 := fun i h0 => by
    obtain ⟨a, -, -, -, c⟩ := h i
    rw [h0, map_zero, zero_eq_mul, or_iff_right a] at c
    exact pow_ne_zero 2 (hQ i) (by linear_combination (-1 / 6) * c)
  choose z Y a b c d s1 s2 s3Impl using fun i => bindEqAdd ![t i, P i, Q i, R i] (hQ i) (hR i) (h i).2.1
  have ev := fun i => (show Tendsto (θ i) (𝓝 0) (𝓝 (t i)) from (hEMembership_2 i).2 ▸ (hEMembership_2 i).1.continuousAt).eventually (s3Impl i)
  have analyticAtGtPolynomial := fun i => (hEMembership_2 i).1.eventually_analyticAt
  have rationalInProof_7 : (fun i => θ i 0) = t := funext fun i => (hEMembership_2 i).2
  let f : Fin 2 × Fin 4 → ℂ → ℂ := fun p u => Y p.1 (θ p.1 u) p.2
  have pairIdentity : ∀ i, Y i (θ i 0) = ![t i, P i, Q i, R i] := fun i => by rw [(hEMembership_2 i).2]; exact s1 i
  have fd : ∀ p, ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt (f p) (zMod_7 (Y p.1 (θ p.1 u)) p.2 * deriv (θ p.1) u) u := fun p => by
    filter_upwards [ev p.1, analyticAtGtPolynomial p.1] with u k1Impl k2Impl using (k1Impl.2.2.1 p.2).comp u k2Impl.differentiableAt.hasDerivAt
  have fa : ∀ p, AnalyticAt ℂ (f p) 0 := fun p =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((fd p).mono fun _ k => k.differentiableAt)
  have hSubalgebraIdentity_8 : ∀ i, subalgebraInProof C f (θ i) := fun i => (subalgebraInProof.gen (i, 0)).congr ((ev i).mono fun _ k => k.2.2.2.1)
  have d0 : deriv (θ 0) =ᶠ[𝓝 0] fun _ => 1 := (hStarIdentity ⟨0, by simp⟩).deriv.mono fun u k => by simpa using k
  have i1Impl := subalgebraInProof.aeval hSubalgebraIdentity_8 (pderiv 1 F)
  have d1 : ∀ᶠ u in 𝓝 (0 : ℂ), aeval (fun i => θ i u) (pderiv 0 F) + aeval (fun i => θ i u) (pderiv 1 F) *
      deriv (θ 1) u = 0 := by
    filter_upwards [d0, eventually_all.2 analyticAtGtPolynomial, (valuationSubringInProof_117 F subfieldInProof_4).eventually_nhds] with u k1Impl k2Impl k3
    simpa [k1Impl] using aevalIdentity_127 (fun i => (k2Impl i).differentiableAt.hasDerivAt) k3
  have groupInProof_4 : ∀ i, D (t i) = deriv (θ i) 0 ∧ subalgebraInProof C f (deriv (θ i)) := Fin.forall_fin_two.2
    ⟨⟨h1.trans d0.self_of_nhds.symm, (subalgebraInProof.contDiffAtEqFderiv_2 1).congr (d0.mono fun u k => by simp [k])⟩, by
      have k1Impl := aevalIdentity_297 D t F
      have k2Impl := d1.self_of_nhds
      rw [subfieldInProof_4, map_zero, Fin.sum_univ_two, h1] at k1Impl
      rw [rationalInProof_7] at k2Impl
      exact mul_left_cancel₀ hcoordEach (by linear_combination -k1Impl - k2Impl),
    ((subalgebraInProof.aeval hSubalgebraIdentity_8 (pderiv 0 F)).existsCharZeroIsAlgClosed.mul (i1Impl.inv (rationalInProof_7 ▸ hcoordEach))).congr (by
      filter_upwards [d1, (i1Impl.analyticAtGtPolynomial fa).continuousAt.eventually_ne (rationalInProof_7 ▸ hcoordEach)] with u k1Impl k2Impl
      rw [mul_inv_eq_iff_eq_mul₀ k2Impl]
      linear_combination -k1Impl)⟩
  have hf : ∀ p, AnalyticAt ℂ (f p) 0 ∧ D (f p 0) = deriv (f p) 0 ∧ subalgebraInProof C f (deriv (f p)) := by
    rintro ⟨i, e⟩
    refine ⟨fa _, ?_, (subalgebraInProof.mul (g := fun u => zMod_7 (Y i (θ i u)) e) ?_ (groupInProof_4 i).2).congr
      ((fd (i, e)).mono fun u k => k.deriv.symm)⟩
    · rw [(fd (i, e)).self_of_nhds.deriv, ← (groupInProof_4 i).1]
      obtain ⟨-, -, r1, r2, addBound⟩ := h i
      simp only [f, pairIdentity]
      fin_cases e <;> simp [zMod_7, r1, r2, addBound, mul_comm]
    · have g1 := subalgebraInProof.gen (C := C) (f := f) (i, 1)
      have g2 := subalgebraInProof.gen (C := C) (f := f) (i, 2)
      have continuousLinearMapInProof := subalgebraInProof.gen (C := C) (f := f) (i, 3)
      fin_cases e
      · exact (subalgebraInProof.contDiffAtEqFderiv_2 1).congr (Eventually.of_forall fun u => by simp [zMod_7])
      · exact (g1.pow 2).intermediateFieldGt g2
      · exact (subalgebraInProof.contDiffAtEqFderiv_2 4).mul ((g1.mul g2).intermediateFieldGt continuousLinearMapInProof)
      · exact (subalgebraInProof.contDiffAtEqFderiv_2 6).mul ((g1.mul continuousLinearMapInProof).intermediateFieldGt (g2.pow 2))
  have x0 : ∀ i, upperHalfPlaneOfComplex (z i (θ i 0)) = jInvariant Q R i := fun i => by rw [(ev i).self_of_nhds.2.2.2.2.1, pairIdentity]; rfl
  have ixImpl : ∀ i, subalgebraInProof C f fun u => upperHalfPlaneOfComplex (z i (θ i u)) := fun i =>
    (((subalgebraInProof.contDiffAtEqFderiv_2 1728).mul ((subalgebraInProof.gen (i, 2)).pow 3)).mul ((((subalgebraInProof.gen (i, 2)).pow 3).intermediateFieldGt ((subalgebraInProof.gen (i, 3)).pow 2)).inv
      (by simpa [f, pairIdentity, sub_eq_zero] using (h i).2.1))).congr ((ev i).mono fun u k => k.2.2.2.2.1.symm)
  have matrixInProof_62 : ∀ i, AnalyticAt ℂ (fun u => z i (θ i u)) 0 := fun i => Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ev i, analyticAtGtPolynomial i] with u k1Impl k2Impl using k1Impl.2.1.comp u k2Impl.differentiableAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (ev i).and
    ((matrixInProof_62 i).eventually_analyticAt.and ((ixImpl i).analyticAtGtPolynomial fa).eventually_analyticAt)).and ((valuationSubringInProof_117 H matrixInProof_38).and
      ((subalgebraInProof.aeval ixImpl G).aevalIff D hf (by simpa only [x0] using StdIsUnitSepData))))
  have posOfNeZero : ∀ i, AnalyticOnNhd ℂ (fun u => z i (θ i u)) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have inj := map_injective (σ := Fin 2) (algebraMap C ℂ) (algebraMap C ℂ).injective
  obtain ⟨H', k1Impl, k2Impl⟩ := algebraMapInProof_7 a b c d s2 (map (algebraMap C ℂ) H) ((map_ne_zero_iff _ inj).2 hH)
  have notBallCountable : ∀ i, ∃ s s', (SubmoduleDimCondition.MulIdentityMvPolynomialCondition.constantCoeffEqAlgebraMap hδ _ (posOfNeZero i)).1 s ≠ (SubmoduleDimCondition.MulIdentityMvPolynomialCondition.constantCoeffEqAlgebraMap hδ _ (posOfNeZero i)).1 s' := fun i => by
    by_contra! hc
    obtain ⟨v, hvImpl⟩ : ∃ v, ∀ᶠ u in 𝓝 (0 : ℂ), z i (θ i u) = v :=
      ⟨_, (SubmoduleDimCondition.MulIdentityMvPolynomialCondition.mulIff_21 hδ _ (posOfNeZero i) (z i (θ i ((δ * (1 / 2 : ℝ) : ℝ) : ℂ)))).1 fun s => by
        simpa [SubmoduleDimCondition.MulIdentityMvPolynomialCondition.constantCoeffEqAlgebraMap] using hc s ⟨1 / 2, by norm_num⟩⟩
    refine (h i).1 ((groupInProof_4 i).1.trans ((hasDerivAt_const 0 ((a i * v + b i) / (c i * v + d i))).congr_of_eventuallyEq
      ?_).deriv)
    filter_upwards [hvImpl, ev i] with u k3 k4
    rw [← k3]
    exact eq_div_of_mul_eq k4.2.2.2.2.2.1 k4.2.2.2.2.2.2
  have hm := fun s : Z.IooCarrier => hb _ (SubmoduleDimCondition.MulIdentityMvPolynomialCondition.tailGtIffFrame hδ s.2)
  have e2 : ∀ v : Fin 2 → ℂ, ![v 0, v 1] = v := fun v => funext fun k => by fin_cases k <;> rfl
  obtain ⟨N, n1, n2Impl⟩ := Z.SubmoduleSubmonoidMatrixCondition_6 Z.CoeCoeRingHomEqOnOfDerivEqTheory.hFIoo _ _ (SubmoduleDimCondition.MulIdentityMvPolynomialCondition.constantCoeffEqAlgebraMap hδ _ (posOfNeZero 0)).2 (SubmoduleDimCondition.MulIdentityMvPolynomialCondition.constantCoeffEqAlgebraMap hδ _ (posOfNeZero 1)).2
    (fun s => ((hm s).1 0).1.1) (fun s => ((hm s).1 1).1.1) (notBallCountable 0) (notBallCountable 1) H' (map (algebraMap C ℂ) G) k1Impl
    ((map_ne_zero_iff _ inj).2 hG) (fun s => (congrArg (eval · H') (e2 fun i => z i (θ i _))).trans
      (k2Impl _ _ (fun i => ((hm s).1 i).1.2.2.2.2.2.2) ((eval_map ..).trans (hm s).2.1)))
    fun s => (congrArg (eval · _) (e2 fun i => upperHalfPlaneOfComplex (z i (θ i _)))).trans ((eval_map ..).trans (hm s).2.2)
  obtain ⟨Φ, -, hΦ⟩ := rangeMvPolynomial_3 N (Nat.pos_of_ne_zero fun h0 =>
    JInvariantUnlikelyIntersections.notImPosUpperHalfPlane _ _ (h0 ▸ n2Impl ⟨1 / 2, by norm_num⟩))
  refine ⟨N, n1.trans ((degreeOf_le_totalDegree _ _).trans (Finset.sup_mono (support_map_subset _ _))), (hΦ _ _).1 ?_⟩
  have k3 := (SubmoduleDimCondition.MulIdentityMvPolynomialCondition.mulIff_21 hδ (fun u => aeval (fun i => upperHalfPlaneOfComplex (z i (θ i u))) Φ) (fun u hu =>
    Z.CoeImPosOneCoeTheory.analyticAtGtMvPolynomial_3 _ u (fun i => ((hb u hu).1 i).2.2) Φ) 0).1 fun s =>
      (congrArg (aeval · Φ) (e2 _).symm).trans ((hΦ _ _).2 (n2Impl s))
  simpa only [x0, e2] using k3.self_of_nhds

end ModularOptimalSubvarieties.A

theorem ModularOptimalSubvarieties.invMulCancelAddBoundMap : ModularOptimalSubvarieties.AlgebrCondition → ModularOptimalSubvarieties.MvPolynomialAnalyticOnNhdCondition := by
  intro _ C D t P Q R H G h
  refine ModularOptimalSubvarieties.A.existsTotalDegree C ((D (t 0))⁻¹ • D) t P Q R H G (fun i => ?_) (inv_mul_cancel₀ (h 0).1)
  obtain ⟨a, b, r1, r2, addBound⟩ := h i
  refine ⟨mul_ne_zero (inv_ne_zero (h 0).1) a, b, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.smul_apply, smul_eq_mul, r1, r2, addBound, mul_assoc]
