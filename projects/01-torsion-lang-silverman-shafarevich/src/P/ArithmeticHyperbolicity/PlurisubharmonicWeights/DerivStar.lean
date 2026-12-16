import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_8.ConjCLEApplyAnalyticAtLogTheory

variable {N : ℕ}

theorem analyticAtGt_52 {X : ℂ → Space N} {z : ℂ} (hX : AnalyticAt ℂ X z) (i : Fin N) :
    AnalyticAt ℝ (fun t => X t i) z :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt (X z)).comp hX).restrictScalars

theorem analyticAtGtStar_4 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => star (f t)) z :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf

theorem analyticAtGt_43 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).re) z :=
  (Complex.reCLM.analyticAt (f z)).comp hf

theorem analyticAtGt_59 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).im) z :=
  (Complex.imCLM.analyticAt (f z)).comp hf

theorem detIdentityEqSum (v : Space N) : detIdentity v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold detIdentity; congr 1; ext i; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem detIdentityEqStar_2 (v : Space N) : (detIdentity v : ℂ) = star v ⬝ᵥ v := by
  unfold detIdentity; simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  congr 1; ext i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

theorem analyticAtGtDetIdentity {X : ℂ → Space N} {z : ℂ} (hX : AnalyticAt ℂ X z) : AnalyticAt ℝ (fun t => detIdentity (X t)) z := by
  simp only [detIdentityEqSum]
  have : (fun t => ∑ i, ((X t i).re ^ 2 + (X t i).im ^ 2)) = ∑ i, fun t => ((X t i).re ^ 2 + (X t i).im ^ 2) := by
    ext t; simp
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => ((analyticAtGt_43 (analyticAtGt_52 hX i)).pow 2).add ((analyticAtGt_59 (analyticAtGt_52 hX i)).pow 2)

theorem analyticAtGtStar_3 {X V : ℂ → Space N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hV : AnalyticAt ℂ V z) :
    AnalyticAt ℝ (fun t => star (X t) ⬝ᵥ V t) z := by
  have : (fun t => star (X t) ⬝ᵥ V t) = ∑ i, fun t => star (X t i) * V t i := by
    ext t; simp [dotProduct]
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => (analyticAtGtStar_4 (analyticAtGt_52 hX i)).mul (analyticAtGt_52 hV i)

theorem arithmeticPos_2 {v : Space N} (hvImpl : v ≠ 0) : 0 < detIdentity v := by
  unfold detIdentity
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hvImpl (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

def HasFDerivAtCondition (f : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop := ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' z ∧ ‖f'‖ ≤ M

theorem HasFDerivAtCondition.mul {f g : ℂ → ℂ} {z : ℂ} {Mf AbsNatAbsMaxNoIndexClass : ℝ} (hf : HasFDerivAtCondition f z Mf) (hg : HasFDerivAtCondition g z AbsNatAbsMaxNoIndexClass) :
    HasFDerivAtCondition (fun t => f t * g t) z (‖f z‖ * AbsNatAbsMaxNoIndexClass + ‖g z‖ * Mf) := by
  obtain ⟨f', hf', existsNumberFieldFinrank⟩ := hf
  obtain ⟨g', hg', valuationSubringInProof_2⟩ := hg
  refine ⟨f z • g' + g z • f', hf'.mul hg', ?_⟩
  calc ‖f z • g' + g z • f'‖ ≤ ‖f z • g'‖ + ‖g z • f'‖ := norm_add_le _ _
    _ ≤ ‖f z‖ * ‖g'‖ + ‖g z‖ * ‖f'‖ := add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖f z‖ * AbsNatAbsMaxNoIndexClass + ‖g z‖ * Mf := by gcongr

theorem HasFDerivAtCondition.conj {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : HasFDerivAtCondition f z M) : HasFDerivAtCondition (fun t => star (f t)) z M := by
  obtain ⟨f', hf', existsNumberFieldFinrank⟩ := hf
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp f', ?_, ?_⟩
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf'
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) existsNumberFieldFinrank) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.norm_conj]
    exact (f'.le_opNorm h).trans (by gcongr)

theorem HasFDerivAtCondition.mprInProof {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} {M : ι → ℝ} (hf : ∀ i ∈ s, HasFDerivAtCondition (f i) z (M i)) :
    HasFDerivAtCondition (fun t => ∑ i ∈ s, f i t) z (∑ i ∈ s, M i) := by
  choose f' hf' existsNumberFieldFinrank using hf
  refine ⟨∑ i ∈ s.attach, f' i.1 i.2, ?_, ?_⟩
  · have := HasFDerivAt.sum (u := s.attach) (A := fun i => f i.1) (A' := fun i => f' i.1 i.2)
      (x := z) (fun i _ => hf' i.1 i.2)
    convert this using 1
    ext t; simp only [Finset.sum_apply]; exact (Finset.sum_attach s (fun i => f i t)).symm
  · calc ‖∑ i ∈ s.attach, f' i.1 i.2‖ ≤ ∑ i ∈ s.attach, ‖f' i.1 i.2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s.attach, M i.1 := Finset.sum_le_sum fun i _ => existsNumberFieldFinrank i.1 i.2
      _ = ∑ i ∈ s, M i := Finset.sum_attach s M


theorem HasFDerivAtCondition.fderivIdentity {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : HasFDerivAtCondition f z M) (h0 : f z ≠ 0) :
    HasFDerivAtCondition (fun t => (f t)⁻¹) z (M / ‖f z‖ ^ 2) := by
  obtain ⟨f', hf', existsNumberFieldFinrank⟩ := hf
  have hd := ((hasFDerivAt_inv h0).restrictScalars ℝ).comp z hf'
  refine ⟨_, hd, ?_⟩
  have hp : 0 < ‖f z‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) existsNumberFieldFinrank) hp.le) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_neg, norm_inv, norm_pow]
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((f'.le_opNorm h).trans (by gcongr)) hp.le

theorem HasFDerivAtCondition.apply {X : ℂ → Space N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (i : Fin N) :
    HasFDerivAtCondition (fun t => X t i) z ‖deriv X z‖ := by
  have h2 : HasDerivAt (fun t => X t i) (deriv X z i) z := hasDerivAt_pi.mp hX.hasDerivAt i
  refine ⟨_, h2.hasFDerivAt.restrictScalars ℝ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
  rw [mul_comm]; gcongr; exact norm_le_pi_norm (deriv X z) i

theorem HasFDerivAtCondition.normLeFderiv_2 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : HasFDerivAtCondition f z M) : ‖endInProof_2 f z 1‖ ≤ M ∧ ‖fderivInProof_2 f z 1‖ ≤ M := by
  obtain ⟨f', hf', existsNumberFieldFinrank⟩ := hf
  have h1 : ‖f' 1‖ ≤ M := (f'.le_opNorm 1).trans (by simpa using existsNumberFieldFinrank)
  have h2 : ‖f' (I • (1 : ℂ))‖ ≤ M := (f'.le_opNorm _).trans (by simpa using existsNumberFieldFinrank)
  unfold endInProof_2 fderivInProof_2; rw [hf'.fderiv]
  constructor
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 - I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 + I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith

theorem HasFDerivAtCondition.mono {f : ℂ → ℂ} {z : ℂ} {M M' : ℝ} (hf : HasFDerivAtCondition f z M) (h : M ≤ M') : HasFDerivAtCondition f z M' := by
  obtain ⟨f', hf', existsNumberFieldFinrank⟩ := hf; exact ⟨f', hf', existsNumberFieldFinrank.trans h⟩

theorem normLeDetIdentity_2 (v : Space N) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have h0 : 0 ≤ detIdentity v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := by gcongr
    _ = detIdentity v := Real.sq_sqrt h0

theorem HasFDerivAtCondition.starGt_4 {X V : ℂ → Space N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (hNormLeT : ‖X z‖ ≤ T) (hNormLeT_2 : ‖V z‖ ≤ T) :
    HasFDerivAtCondition (fun t => ∑ i, star (X t i) * V t i) z (N * T * (‖deriv X z‖ + ‖deriv V z‖)) := by
  refine (HasFDerivAtCondition.mprInProof Finset.univ fun i _ => (HasFDerivAtCondition.apply hX i).conj.mul (HasFDerivAtCondition.apply hV i)).mono ?_
  have : ∀ i ∈ Finset.univ, ‖star (X z i)‖ * ‖deriv V z‖ + ‖V z i‖ * ‖deriv X z‖ ≤
      T * (‖deriv X z‖ + ‖deriv V z‖) := by
    intro i _
    have a1 : ‖star (X z i)‖ ≤ T := by rw [norm_star]; exact (norm_le_pi_norm (X z) i).trans hNormLeT
    have a2 : ‖V z i‖ ≤ T := (norm_le_pi_norm (V z) i).trans hNormLeT_2
    nlinarith [norm_nonneg (deriv X z), norm_nonneg (deriv V z)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]; ring

theorem starIdentity_34 (X V : ℂ → Space N) :
    (fun t => star (X t) ⬝ᵥ V t / (detIdentity (X t) : ℂ)) =
      fun t => (∑ i, star (X t i) * V t i) * (∑ i, star (X t i) * X t i)⁻¹ := by
  funext t; rw [detIdentityEqStar_2, div_eq_mul_inv]; rfl

theorem HasFDerivAtCondition.starGt_2 {X V : ℂ → Space N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (hNormLeT : ‖X z‖ ≤ T) (hNormLeT_2 : ‖V z‖ ≤ T) (h1 : 1 ≤ T * ‖X z‖) :
    HasFDerivAtCondition (fun t => star (X t) ⬝ᵥ V t / (detIdentity (X t) : ℂ)) z
      ((2 * N ^ 2 * T ^ 7 + N * T ^ 3) * (‖deriv X z‖ + ‖deriv V z‖)) := by
  rw [starIdentity_34]
  have hT : 0 < T := by
    by_contra h; push Not at h; nlinarith [norm_nonneg (X z)]
  have hρ : (∑ i, star (X z i) * X z i) = (detIdentity (X z) : ℂ) := by rw [detIdentityEqStar_2]; rfl
  have hn : 1 / T ^ 2 ≤ detIdentity (X z) := by
    refine le_trans ?_ (normLeDetIdentity_2 _)
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (X z)]
  have hnp : 0 < detIdentity (X z) := lt_of_lt_of_le (by positivity) hn
  have hLeTransIdentity_4 : ‖∑ i, star (X z i) * X z i‖ = detIdentity (X z) := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg hnp.le]
  have kInProof : (∑ i, star (X z i) * X z i) ≠ 0 := by
    intro h; rw [h, norm_zero] at hLeTransIdentity_4; linarith
  have hu := HasFDerivAtCondition.starGt_4 hX hV hNormLeT hNormLeT_2
  have hr := (HasFDerivAtCondition.starGt_4 hX hX hNormLeT hNormLeT).fderivIdentity kInProof
  refine (hu.mul hr).mono ?_
  rw [hLeTransIdentity_4, norm_inv, hLeTransIdentity_4]
  have hunImpl : ‖∑ i, star (X z i) * V z i‖ ≤ N * T ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖star (X z i) * V z i‖ ≤ T ^ 2 := by
      intro i _
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul ((norm_le_pi_norm (X z) i).trans hNormLeT) ((norm_le_pi_norm (V z) i).trans hNormLeT_2)
        (norm_nonneg _) hT.le
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ]
  set a := ‖deriv X z‖
  set b := ‖deriv V z‖
  set ρ := detIdentity (X z)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hinv : ρ⁻¹ ≤ T ^ 2 := by
    rw [inv_le_comm₀ hnp (by positivity)]; simpa using hn
  have hinv2 : (ρ ^ 2)⁻¹ ≤ T ^ 4 := by
    rw [← inv_pow]; calc (ρ⁻¹) ^ 2 ≤ (T ^ 2) ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : ‖∑ i, star (X z i) * V z i‖ * (N * T * (a + a) / ρ ^ 2) ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) := by
    rw [div_eq_mul_inv]
    have : N * T * (a + a) * (ρ ^ 2)⁻¹ ≤ N * T * (2 * a) * T ^ 4 := by
      rw [two_mul]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    exact mul_le_mul hunImpl this (by positivity) (by positivity)
  have e2 : ρ⁻¹ * (N * T * (a + b)) ≤ T ^ 2 * (N * T * (a + b)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  calc _ ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) + T ^ 2 * (N * T * (a + b)) := add_le_add e1 e2
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hN hN) (pow_nonneg hT.le 7), mul_nonneg hN (pow_nonneg hT.le 3)]


theorem integrableOnGtDeriv_7 {X : ℂ → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
  (((hX.deriv.continuousOn).norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

theorem closedBallLeBall_2 (N : ℕ) (T : ℝ) : ∃ C, ∀ (X V : ℂ → Space N), AnalyticOnNhdClosedBallCondition T X → AnalyticOnNhdClosedBallCondition T V →
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) →
    ∫ z in ball (0 : ℂ) 1, ‖endInProof_2 (fun t => star (X t) ⬝ᵥ V t / detIdentity (X t)) z 1‖ ^ 2 ≤ C ∧
    ∫ z in ball (0 : ℂ) 1, ‖fderivInProof_2 (fun t => star (X t) ⬝ᵥ V t / detIdentity (X t)) z 1‖ ^ 2 ≤ C := by
  set K : ℝ := 2 * N ^ 2 * T ^ 7 + N * T ^ 3
  refine ⟨2 * K ^ 2 * (T + T), fun X V hX hV h1 => ?_⟩
  have hptImpl : ∀ z ∈ ball (0 : ℂ) 1,
      ‖endInProof_2 (fun t => star (X t) ⬝ᵥ V t / detIdentity (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ∧
      ‖fderivInProof_2 (fun t => star (X t) ⬝ᵥ V t / detIdentity (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hb := (HasFDerivAtCondition.starGt_2 ((hX.1 z hz').differentiableAt) ((hV.1 z hz').differentiableAt) (hX.2.1 z hz')
      (hV.2.1 z hz') (h1 z hz')).normLeFderiv_2
    have key : ∀ w : ℝ, 0 ≤ w → w ≤ K * (‖deriv X z‖ + ‖deriv V z‖) →
        w ^ 2 ≤ 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
      intro w hw hwK
      have hK : w ^ 2 ≤ (K * (‖deriv X z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ hw hwK 2
      nlinarith [sq_nonneg (K * (‖deriv X z‖ - ‖deriv V z‖))]
    exact ⟨key _ (norm_nonneg _) hb.1, key _ (norm_nonneg _) hb.2⟩
  have hint : Integrable (fun z => 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((integrableOnGtDeriv_7 hX.1).add (integrableOnGtDeriv_7 hV.1)).const_mul _
  have hvalImpl : ∫ z in ball (0 : ℂ) 1, 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ≤ 2 * K ^ 2 * (T + T) := by
    rw [integral_const_mul, integral_add (integrableOnGtDeriv_7 hX.1) (integrableOnGtDeriv_7 hV.1)]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.2.2 hV.2.2) (by positivity)
  constructor
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) hvalImpl
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (hptImpl z hz).1)
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) hvalImpl
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (hptImpl z hz).2)


theorem analyticOnNhdGtStar {X V : ℂ → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hClosedBallMembership : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) :
    AnalyticOnNhd ℝ (fun t => star (X t) ⬝ᵥ V t / detIdentity (X t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => measurableEqCons (X t) (V t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => Real.log (detIdentity (X t))) (closedBall 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hn := arithmeticPos_2 (hClosedBallMembership z hz)
    exact (analyticAtGtStar_3 (hX z hz) (hV z hz)).div ((Complex.ofRealCLM.analyticAt _).comp (analyticAtGtDetIdentity (hX z hz)))
      (by exact_mod_cast hn.ne')
  · have hn := arithmeticPos_2 (hClosedBallMembership z hz)
    have he : (fun t => measurableEqCons (X t) (V t)) = fun t => (detIdentity (X t) * detIdentity (V t) -
        ((star (X t) ⬝ᵥ V t).re ^ 2 + (star (X t) ⬝ᵥ V t).im ^ 2)) / detIdentity (X t) ^ 2 := by
      funext t; unfold measurableEqCons; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [he]
    have hd := analyticAtGtStar_3 (hX z hz) (hV z hz)
    exact (((analyticAtGtDetIdentity (hX z hz)).mul (analyticAtGtDetIdentity (hV z hz))).sub (((analyticAtGt_43 hd).pow 2).add ((analyticAtGt_59 hd).pow 2))).div
      ((analyticAtGtDetIdentity (hX z hz)).pow 2) (by positivity)
  · exact AnalyticAt.comp (g := Real.log) (f := fun t => detIdentity (X t)) (analyticAt_log (arithmeticPos_2 (hClosedBallMembership z hz)))
      (analyticAtGtDetIdentity (hX z hz))

end Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_8.ConjCLEApplyAnalyticAtLogTheory
