import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame
import P.ArithmeticHyperbolicity.FrameWeightBounds.ExpBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.ContDiffOnGt
import P.ArithmeticHyperbolicity.FrameWeightBounds.ClosedBallLeBall
import P.ArithmeticHyperbolicity.HyperbolicCones.MvPolynomialIdentity
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ValueEqZero2
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ContDiffGt

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.DerivConstContDiffAtSndTheory

open ConjTransposeContDiffTheory StarEvalTheory

variable {N R : ℕ}


private theorem detIdentityNeZero {y : Space N} (hy : y ≠ 0) : detIdentity y ≠ 0 := by
  intro h
  apply hy
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i (Finset.mem_univ i)
  simpa using h'

private theorem normIdentity_3 (a : ℂ) (y : Space N) : detIdentity (a • y) = ‖a‖ ^ 2 * detIdentity y := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem normLeDetIdentity (y : Space N) : ‖y‖ ^ 2 ≤ detIdentity y := by
  have h0 : 0 ≤ detIdentity y := Finset.sum_nonneg fun _ _ => by positivity
  have : ‖y‖ ≤ Real.sqrt (detIdentity y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (detIdentity y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = detIdentity y := Real.sq_sqrt h0

private theorem smulApplySmulEqMulEq_10 {a : ℂ} (ha : a ≠ 0) (y : Space N) (l : Fin N) : spaceInProof_3 (a • y) l = spaceInProof_3 y l := by
  funext k
  simp only [spaceInProof_3, Pi.smul_apply, smul_eq_mul, normIdentity_3, star_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rcases eq_or_ne (detIdentity y) 0 with h | h
  · simp [h]
  · have hn : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * star a := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
    rw [hn]
    have ha' : star a ≠ 0 := star_ne_zero.2 ha
    field_simp

theorem expBoundIdentity_9 {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (hσ : ∀ i l, (σ i l).IsHomogeneous e)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : Space N) :
    expBound σ c (a • y) = ‖a‖ ^ (2 * e) / ‖a‖ ^ 2 * expBound σ c y := by
  unfold expBound
  have hvImpl : ∀ l, (fun i => spaceInProof_3 (a • y) l ⬝ᵥ fun k => MvPolynomial.eval (a • y) (σ i k)) =
      (a ^ e) • fun i => spaceInProof_3 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k) := by
    intro l
    funext i
    rw [smulApplySmulEqMulEq_10 ha]
    have : (fun k => MvPolynomial.eval (a • y) (σ i k)) = (a ^ e) • fun k => MvPolynomial.eval y (σ i k) := by
      funext k
      rw [EvalContinuousLinearMapHasStrictTheory.mvPolynomialIdentity_13 (hσ i k)]
      rfl
    rw [this, dotProduct_smul]
    rfl
  simp only [hvImpl, StarDotProductMulVecCommStarDotTheory.distBoundIdentity, ContDiffOnPiStarNeZeroTheory.keyStarEq c ha, ← Finset.mul_sum, normIdentity_3, norm_pow]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [← pow_mul, mul_comm e 2]
  rcases eq_or_ne (detIdentity y) 0 with h | h
  · simp [h]
  · field_simp

private theorem contDiffAtExpBound (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (expBound σ c) y := by
  have hContDiffEqContDiffId : ContDiffAt ℝ 2 (detIdentity : Space N → ℝ) y := ContDiffOnProdImStarDotProductMulTheory.contDiffGt.contDiffAt
  have hContDiffAtIdentity_12 : ContDiffAt ℝ 2 (fun x : Space N => ((detIdentity x : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y hContDiffEqContDiffId
  have hByIdentity_279 : ContDiffAt ℝ 2 (fun x : Space N => (((detIdentity x)⁻¹ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (hContDiffEqContDiffId.inv (detIdentityNeZero hy))
  have hcoord : ∀ k, ContDiffAt ℝ 2 (fun x : Space N => x k) y := fun k => (contDiff_apply ℝ ℂ k).contDiffAt
  have hconj : ∀ k, ContDiffAt ℝ 2 (fun x : Space N => star (x k)) y := fun k =>
    Complex.conjCLE.contDiff.contDiffAt.comp y (hcoord k)
  have mulLeAdd : ∀ l k, ContDiffAt ℝ 2 (fun x : Space N => spaceInProof_3 x l k) y := by
    intro l k
    have : (fun x : Space N => spaceInProof_3 x l k) =
        fun x => (if l = k then 1 else 0) - x l * star (x k) * (((detIdentity x)⁻¹ : ℝ) : ℂ) := by
      funext x
      simp [spaceInProof_3, div_eq_mul_inv]
    rw [this]
    exact contDiffAt_const.sub (((hcoord l).mul (hconj k)).mul hByIdentity_279)
  have heval : ∀ p : MvPolynomial (Fin N) ℂ, ContDiffAt ℝ 2 (fun x : Space N => MvPolynomial.eval x p) y :=
    fun p => ((EvalContinuousLinearMapHasStrictTheory.analyticAtGtMvPolynomial p y).contDiffAt).restrict_scalars ℝ
  have hcert : ContDiffAt ℝ 2 (fun x : Space N => fun i j => matrixInProof_115 c x i j) y :=
    ((ContDiffOnPiStarNeZeroTheory.contDiffOnGt c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hsum : ContDiffAt ℝ 2 (fun x : Space N =>
      ∑ l, distBound_4 (matrixInProof_115 c x) fun i => spaceInProof_3 x l ⬝ᵥ fun k => MvPolynomial.eval x (σ i k)) y := by
    refine ContDiffAt.sum fun l _ => ?_
    refine ContDiffOnProdImStarDotProductMulTheory.contDiffAtGtDistBound (G := fun x i j => matrixInProof_115 c x i j) hcert ?_
    refine contDiffAt_pi.2 fun i => ?_
    exact ContDiffAt.sum fun k _ => (mulLeAdd l k).mul (heval _)
  exact hsum.div hContDiffEqContDiffId (detIdentityNeZero hy)

private def detIdentityExpBound (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (q : ℂ × Space N) : ℝ :=
  ‖q.1‖ ^ 2 * (detIdentity q.2 ^ β * expBound σ c q.2)

private theorem contDiffAtInProof_16 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {q : ℂ × Space N} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (detIdentityExpBound σ c β) q := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℂ × Space N => ‖q.1‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun q : ℂ × Space N => detIdentity q.2 ^ β) q :=
    (ContDiffOnProdImStarDotProductMulTheory.contDiffGt.contDiffAt.comp q contDiffAt_snd).pow β
  have h3 : ContDiffAt ℝ 2 (fun q : ℂ × Space N => expBound σ c q.2) q :=
    (contDiffAtExpBound σ c hq).comp q contDiffAt_snd
  exact h1.mul (h2.mul h3)

private theorem addEqNorm {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ)
    {a : ℂ} (ha : a ≠ 0) (w : ℂ) (y : Space N) :
    detIdentityExpBound σ c (b + 1) (w, a • y) = (‖a‖ ^ 2) ^ (b + e) * detIdentityExpBound σ c (b + 1) (w, y) := by
  simp only [detIdentityExpBound, expBoundIdentity_9 hσ c ha, normIdentity_3]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  ring

private theorem isCompactIdentity_3 :
    IsCompact (closedBall (0 : ℂ) 1 ×ˢ {y : Space N | detIdentity y = 1}) := by
  refine (isCompact_closedBall 0 1).prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_eq (ContDiffOnProdImStarDotProductMulTheory.contDiffGt (n := 0)).continuous continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Space N)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h := normLeDetIdentity y
    rw [show detIdentity y = 1 from hy] at h
    nlinarith [norm_nonneg y]

private theorem normLeFderiv_5 (hL : SpaceContDiffAtCondition) {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ) :
    ∃ K ≥ 0, ∀ (X : ℂ → Space N) (z : ℂ), AnalyticAt ℂ X z → X z ≠ 0 → detIdentity (X z) ≤ 1 → ‖z‖ ≤ 1 →
      fderivInProof (fun t => ‖t‖ ^ 2 * (detIdentity (X t) ^ (b + 1) * expBound σ c (X t))) z 1 ≤
        K * (1 + detIdentity (deriv X z) / detIdentity (X z)) := by
  obtain ⟨K, hK0, hK⟩ := FderivApplyOneEqDerivIntegralUndefTheory.fderivLeNorm_2 (f := detIdentityExpBound σ c (b + 1)) isCompactIdentity_3
    fun q hq => contDiffAtInProof_16 σ c (b + 1) fun h0 => by
      have h1 : detIdentity q.2 = 1 := hq.2
      rw [h0] at h1
      simp [detIdentity] at h1
  refine ⟨K, hK0, fun X z hX hValueEqZero_22 hX1 hz => ?_⟩
  set ν := detIdentity (X z) with hν
  have realInProof_32 : 0 < ν := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (detIdentityNeZero hValueEqZero_22).symm
  have hq : 0 ≤ detIdentity (deriv X z) / ν := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) realInProof_32.le
  set a : ℂ := (((Real.sqrt ν)⁻¹ : ℝ) : ℂ) with ha
  have hnorm : ‖a‖ ^ 2 * ν = 1 := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt realInProof_32.le, inv_mul_cancel₀ realInProof_32.ne']
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    simp at hnorm
  set Y : ℂ → ℂ × Space N := fun t => (t, a • X t) with hY
  have hfunImpl : (fun t => ‖t‖ ^ 2 * (detIdentity (X t) ^ (b + 1) * expBound σ c (X t))) =
      (fun x => ν ^ (b + e) * x) ∘ (detIdentityExpBound σ c (b + 1) ∘ Y) := by
    funext t
    simp only [Function.comp, hY, addEqNorm hσ c b ha0]
    rw [show ν ^ (b + e) * ((‖a‖ ^ 2) ^ (b + e) * detIdentityExpBound σ c (b + 1) (t, X t)) =
        detIdentityExpBound σ c (b + 1) (t, X t) by rw [← mul_assoc, ← mul_pow, mul_comm ν, hnorm, one_pow, one_mul]]
    simp only [detIdentityExpBound]
  have hAnalyticAtEqAnalyticAtId : AnalyticAt ℂ Y z := analyticAt_id.prod ((analyticAt_const (v := a)).smul hX)
  have hLtInProof_16 : (Y z).2 ≠ 0 := smul_ne_zero ha0 hValueEqZero_22
  have hKeyIdentity : ContDiffAt ℝ 2 (detIdentityExpBound σ c (b + 1)) (Y z) := contDiffAtInProof_16 σ c (b + 1) hLtInProof_16
  have hcomp : ContDiffAt ℝ 2 (detIdentityExpBound σ c (b + 1) ∘ Y) z :=
    hKeyIdentity.comp z (hAnalyticAtEqAnalyticAtId.contDiffAt.restrict_scalars ℝ)
  have hχ : ContDiffAt ℝ 2 (fun x : ℝ => ν ^ (b + e) * x) ((detIdentityExpBound σ c (b + 1) ∘ Y) z) :=
    contDiffAt_const.mul contDiffAt_id
  rw [hfunImpl, hL.2.2.1 ℂ _ _ z 1 hcomp hχ, hL.2.1 ℂ (ℂ × Space N) _ Y z 1 hKeyIdentity hAnalyticAtEqAnalyticAtId]
  have hd : deriv (fun x : ℝ => ν ^ (b + e) * x) = fun _ => ν ^ (b + e) := by
    funext x
    simp
  have hderiv : fderiv ℂ Y z 1 = (1, a • deriv X z) := by
    have h : HasDerivAt Y (1, a • deriv X z) z :=
      (hasDerivAt_id z).prodMk (hX.differentiableAt.hasDerivAt.const_smul a)
    rw [h.hasFDerivAt.fderiv]
    simp
  rw [hd, hderiv]
  simp only [deriv_const', zero_mul, add_zero]
  have hmem : Y z ∈ closedBall (0 : ℂ) 1 ×ˢ {y : Space N | detIdentity y = 1} := by
    refine ⟨by simpa using hz, ?_⟩
    show detIdentity (a • X z) = 1
    rw [normIdentity_3, hnorm]
  have hlev := (abs_le.1 (hK (Y z) hmem (1, a • deriv X z))).2
  have hvImpl : ‖((1 : ℂ), a • deriv X z)‖ ^ 2 ≤ 1 + detIdentity (deriv X z) / ν := by
    rw [Prod.norm_def]
    have h1 : ‖a • deriv X z‖ ^ 2 ≤ detIdentity (deriv X z) / ν := by
      refine (normLeDetIdentity _).trans ?_
      have h2 : ‖a‖ ^ 2 * detIdentity (deriv X z) * ν = detIdentity (deriv X z) := by rw [mul_right_comm, hnorm, one_mul]
      rw [normIdentity_3, le_div_iff₀ realInProof_32, h2]
    rcases le_total ‖(1 : ℂ)‖ ‖a • deriv X z‖ with h | h
    · rw [max_eq_right h]
      linarith [hq]
    · rw [max_eq_left h]
      simp only [norm_one, one_pow]
      linarith [hq]
  have hpowImpl : ν ^ (b + e) ≤ 1 := pow_le_one₀ realInProof_32.le hX1
  have hMaxEqPowNonneg : 0 ≤ ν ^ (b + e) := by positivity
  have hR : 0 ≤ K * (1 + detIdentity (deriv X z) / ν) :=
    mul_nonneg hK0 (by linarith [hq])
  calc ν ^ (b + e) * fderivInProof (detIdentityExpBound σ c (b + 1)) (Y z) (1, a • deriv X z)
      ≤ ν ^ (b + e) * (K * (1 + detIdentity (deriv X z) / ν)) :=
        mul_le_mul_of_nonneg_left (hlev.trans (mul_le_mul_of_nonneg_left hvImpl hK0)) hMaxEqPowNonneg
    _ ≤ K * (1 + detIdentity (deriv X z) / ν) := by nlinarith

private theorem integrableOnGtFderiv {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => fderivInProof u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => fderivInProof u x 1) z := by
    unfold fderivInProof
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem spaceLeAdd (hL : SpaceContDiffAtCondition) {e : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {β : ℕ}
    (hβ : 1 ≤ β) : ∃ A, ∀ X : ℂ → Space N, AnalyticOnNhd ℂ X (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 ∧ detIdentity (X z) ≤ 1) →
        ∫ z in ball (0 : ℂ) 1, fderivInProof (fun t => ‖t‖ ^ 2 * (detIdentity (X t) ^ β * expBound σ c (X t))) z 1 ≤
          A * (1 + ballDetIdentity X) := by
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := normLeFderiv_5 hL hσ c b
  refine ⟨K * ((volume (ball (0 : ℂ) 1)).toReal + 1), fun X hX hClosedBallMembership => ?_⟩
  have hContinuousIdentity_4 : Continuous (detIdentity : Space N → ℝ) := (ContDiffOnProdImStarDotProductMulTheory.contDiffGt (n := 0)).continuous
  have hfc : ContinuousOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousAt (fun z => detIdentity (deriv X z)) z := hContinuousIdentity_4.continuousAt.comp (hX z hz).deriv.continuousAt
    have h2 : ContinuousAt (fun z => detIdentity (X z)) z := hContinuousIdentity_4.continuousAt.comp (hX z hz).continuousAt
    exact (h1.div h2 (detIdentityNeZero (hClosedBallMembership z hz).1)).continuousWithinAt
  have hfi : IntegrableOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (ball 0 1) :=
    (hfc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => ‖t‖ ^ 2 * (detIdentity (X t) ^ (b + 1) * expBound σ c (X t))) z := fun z hz =>
    (contDiffAtInProof_16 σ c (b + 1) (hClosedBallMembership z hz).1).comp z
      ((analyticAt_id.prod (hX z hz)).contDiffAt.restrict_scalars ℝ)
  have hValueNeZero_36 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) := integrableOn_const measure_ball_lt_top.ne
  have hE : 0 ≤ ballDetIdentity X := setIntegral_nonneg measurableSet_ball fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hV : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  calc ∫ z in ball (0 : ℂ) 1, fderivInProof (fun t => ‖t‖ ^ 2 * (detIdentity (X t) ^ (b + 1) * expBound σ c (X t))) z 1
      ≤ ∫ z in ball (0 : ℂ) 1, K * (1 + detIdentity (deriv X z) / detIdentity (X z)) := by
        refine setIntegral_mono_on (integrableOnGtFderiv hG) ((hValueNeZero_36.add hfi).const_mul K) measurableSet_ball
          fun z hz => hK X z (hX z (ball_subset_closedBall hz)) (hClosedBallMembership z (ball_subset_closedBall hz)).1
            (hClosedBallMembership z (ball_subset_closedBall hz)).2 ?_
        simpa using (mem_ball_zero_iff.1 hz).le
    _ = K * ((volume (ball (0 : ℂ) 1)).toReal + ballDetIdentity X) := by
        rw [integral_const_mul, integral_add hValueNeZero_36 hfi]
        simp [ballDetIdentity, Measure.real]
    _ ≤ K * ((volume (ball (0 : ℂ) 1)).toReal + 1) * (1 + ballDetIdentity X) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

end Arithmetic.Hyperbolic.DerivConstContDiffAtSndTheory
