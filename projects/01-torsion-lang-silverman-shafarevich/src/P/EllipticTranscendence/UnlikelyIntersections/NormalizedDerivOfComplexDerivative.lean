import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.DerivationEqTop
import P.EllipticTranscendence.UnlikelyIntersections.ContinuousLinearMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial Filter Topology Manifold

namespace ModularOptimalSubvarieties.AntilipschitzWithE2MdifferentiableTheory

noncomputable section

theorem hasFDerivAtGtMvPolynomial {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype σ] [DecidableEq σ]
    (g : E → σ → ℂ) (g' : σ → E →L[ℂ] ℂ) (x₀ : E) (hg : ∀ k, HasFDerivAt (fun x => g x k) (g' k) x₀)
    (P : MvPolynomial σ ℂ) :
    HasFDerivAt (fun x => eval (g x) P) (∑ k, eval (g x₀) (pderiv k P) • g' k) x₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x₀
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h1 : ∀ k, eval (g x₀) (pderiv k (p * X i)) • g' k =
        (if k = i then eval (g x₀) p • g' i else 0) + g x₀ i • (eval (g x₀) (pderiv k p) • g' k) := by
      intro k
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : k = i
      · subst h; simp [smul_smul, add_smul]
      · simp [h, Ne.symm h, smul_smul]
    have key : ∑ k, eval (g x₀) (pderiv k (p * X i)) • g' k =
        eval (g x₀) p • g' i + g x₀ i • ∑ k, eval (g x₀) (pderiv k p) • g' k := by
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.smul_sum]
      simp
    simp only [map_mul, eval_X]
    rw [key]
    exact hp.mul (hg i)

theorem analyticAtGtMvPolynomial {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → σ → ℂ) (x₀ : E)
    (hg : ∀ k, AnalyticAt ℂ (fun x => g x k) x₀) (P : MvPolynomial σ ℂ) :
    AnalyticAt ℂ (fun x => eval (g x) P) x₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hg i)

open UpperHalfPlane in
theorem hasDerivAtOfComplex {f : ℍ → ℂ} (hf : MDiff f) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => f (ofComplex w))
      (2 * Real.pi * Complex.I * Derivative.normalizedDerivOfComplex f ⟨z, hz⟩) z := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) z :=
    (mdifferentiable_iff.mp hf z hz).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e : 2 * (Real.pi : ℂ) * Complex.I * Derivative.normalizedDerivOfComplex f ⟨z, hz⟩ =
      deriv (f ∘ ofComplex) z := by
    rw [Derivative.normalizedDerivOfComplex, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  rw [e]
  exact hd.hasDerivAt

theorem hasDerivAtGtZMod_4 {z : ℂ} (hValuePos_50 : 0 < z.im) :
    HasDerivAt (fun w => eisensteinSeriesUpperHalfPlane w 0) (2 * Real.pi * Complex.I / 12 * zMod_7 (eisensteinSeriesUpperHalfPlane z) 0) z := by
  have h := ((hasDerivAt_id' z).const_mul (2 * (Real.pi : ℂ) * Complex.I)).div_const 12
  have e : zMod_7 (eisensteinSeriesUpperHalfPlane z) 0 = 1 := rfl
  rw [e]
  exact HasDerivAt.congr_deriv (f := fun w => eisensteinSeriesUpperHalfPlane w 0) h (by ring)

theorem hasDerivAtGtZMod_5 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => eisensteinSeriesUpperHalfPlane w 1) (2 * Real.pi * Complex.I / 12 * zMod_7 (eisensteinSeriesUpperHalfPlane z) 1) z := by
  have R := UnlikelyIntersections.Z.E2SlashActionHasDerivAtDenomZpowTheory.univIdentityZeroApply ⟨z, hz⟩
  have algebraMapAdjoinRoot : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  have h := hasDerivAtOfComplex E2_mdifferentiable hz
  rw [R.1] at h
  have e : zMod_7 (eisensteinSeriesUpperHalfPlane z) 1 = EisensteinSeries.E2 ⟨z, hz⟩ ^ 2 - ModularForm.E₄ ⟨z, hz⟩ := by simp [zMod_7, eisensteinSeriesUpperHalfPlane, algebraMapAdjoinRoot]
  rw [e]
  exact HasDerivAt.congr_deriv (f := fun w => eisensteinSeriesUpperHalfPlane w 1) h (by ring)

theorem hasDerivAtGtZMod_2 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => eisensteinSeriesUpperHalfPlane w 2) (2 * Real.pi * Complex.I / 12 * zMod_7 (eisensteinSeriesUpperHalfPlane z) 2) z := by
  have R := UnlikelyIntersections.Z.E2SlashActionHasDerivAtDenomZpowTheory.univIdentityZeroApply ⟨z, hz⟩
  have algebraMapAdjoinRoot : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  have h := hasDerivAtOfComplex (ModularFormClass.holo ModularForm.E₄) hz
  rw [R.2.1] at h
  have e : zMod_7 (eisensteinSeriesUpperHalfPlane z) 2 = 4 * (EisensteinSeries.E2 ⟨z, hz⟩ * ModularForm.E₄ ⟨z, hz⟩ - ModularForm.E₆ ⟨z, hz⟩) := by
    simp [zMod_7, eisensteinSeriesUpperHalfPlane, algebraMapAdjoinRoot]
  rw [e]
  exact HasDerivAt.congr_deriv (f := fun w => eisensteinSeriesUpperHalfPlane w 2) h (by ring)

theorem hasDerivAtGtZMod_6 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => eisensteinSeriesUpperHalfPlane w 3) (2 * Real.pi * Complex.I / 12 * zMod_7 (eisensteinSeriesUpperHalfPlane z) 3) z := by
  have R := UnlikelyIntersections.Z.E2SlashActionHasDerivAtDenomZpowTheory.univIdentityZeroApply ⟨z, hz⟩
  have algebraMapAdjoinRoot : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  have h := hasDerivAtOfComplex (ModularFormClass.holo ModularForm.E₆) hz
  rw [R.2.2] at h
  have e : zMod_7 (eisensteinSeriesUpperHalfPlane z) 3 = 6 * (EisensteinSeries.E2 ⟨z, hz⟩ * ModularForm.E₆ ⟨z, hz⟩ - ModularForm.E₄ ⟨z, hz⟩ ^ 2) := by
    simp [zMod_7, eisensteinSeriesUpperHalfPlane, algebraMapAdjoinRoot]
  rw [e]
  exact HasDerivAt.congr_deriv (f := fun w => eisensteinSeriesUpperHalfPlane w 3) h (by ring)

theorem hasDerivAtGtZMod_3 {z : ℂ} (hz : 0 < z.im) (e : Fin 4) :
    HasDerivAt (fun w => eisensteinSeriesUpperHalfPlane w e) (2 * Real.pi * Complex.I / 12 * zMod_7 (eisensteinSeriesUpperHalfPlane z) e) z := by
  fin_cases e
  · exact hasDerivAtGtZMod_4 hz
  · exact hasDerivAtGtZMod_5 hz
  · exact hasDerivAtGtZMod_2 hz
  · exact hasDerivAtGtZMod_6 hz

theorem analyticAtGt_55 {z : ℂ} (hz : 0 < z.im) (e : Fin 4) : AnalyticAt ℂ (fun w => eisensteinSeriesUpperHalfPlane w e) z :=
  DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.im})
    (fun _ hw => (hasDerivAtGtZMod_3 hw e).differentiableAt.differentiableWithinAt)
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

variable {n : ℕ} (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ)

def polynomialInProof_2 (z : Fin n → ℂ) : Fin n → ℂ := fun j => eval (fun k => eisensteinSeriesUpperHalfPlane (z k.1) k.2) (F j)

def Jm (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j i => ∑ e, eval (fun k => eisensteinSeriesUpperHalfPlane (z k.1) k.2) (pderiv (i, e) (F j)) * zMod_7 (eisensteinSeriesUpperHalfPlane (z i)) e

def matrixInProof_25 (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j => ∑ k : Fin n × Fin 4, eval (fun k => eisensteinSeriesUpperHalfPlane (z k.1) k.2) (pderiv k (F j)) •
    ((2 * Real.pi * Complex.I / 12 * zMod_7 (eisensteinSeriesUpperHalfPlane (z k.1)) k.2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k.1)

theorem hasFDerivAtPolynomial {z : Fin n → ℂ} (hz : ∀ i, 0 < (z i).im) : HasFDerivAt (polynomialInProof_2 F) (matrixInProof_25 F z) z := by
  classical
  have hg : ∀ k : Fin n × Fin 4, HasFDerivAt (fun x : Fin n → ℂ => eisensteinSeriesUpperHalfPlane (x k.1) k.2)
      ((2 * Real.pi * Complex.I / 12 * zMod_7 (eisensteinSeriesUpperHalfPlane (z k.1)) k.2) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k.1) z := fun k => by
    have h := (hasDerivAtGtZMod_3 (hz k.1) k.2).comp_hasFDerivAt (f := fun x : Fin n → ℂ => x k.1) z
      (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) k.1 z)
    exact h
  exact hasFDerivAt_pi.2 fun j => hasFDerivAtGtMvPolynomial _ _ z hg (F j)

theorem matrixEqMulVec (z v : Fin n → ℂ) :
    matrixInProof_25 F z v = (2 * Real.pi * Complex.I / 12 : ℂ) • (Jm F z).mulVec v := by
  ext j
  simp only [matrixInProof_25, ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Jm, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  ring

theorem existsAntilipschitzWithMatrix {z : Fin n → ℂ} (h : (Jm F z).det ≠ 0) : ∃ C, AntilipschitzWith C (matrixInProof_25 F z) := by
  have hinj : Function.Injective (matrixInProof_25 F z) := by
    intro v w hvw
    rw [matrixEqMulVec, matrixEqMulVec] at hvw
    have hc : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact Matrix.mulVec_injective_of_det_ne_zero h (smul_right_injective _ hc hvw)
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith ((matrixInProof_25 F z : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨C, hC⟩

theorem existsIsTranscendenceBasisCardinal {z : Fin n → ℂ} (hz : ∀ i, 0 < (z i).im) (h : (Jm F z).det ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z, polynomialInProof_2 F w ≠ 0 :=
  (hasFDerivAtPolynomial F hz).eventually_ne (existsAntilipschitzWithMatrix F h)

theorem analyticAtGtPolynomial_2 {z : Fin n → ℂ} (hz : ∀ i, 0 < (z i).im) (j : Fin n) :
    AnalyticAt ℂ (fun w => polynomialInProof_2 F w j) z := by
  have hg : ∀ k : Fin n × Fin 4, AnalyticAt ℂ (fun x : Fin n → ℂ => eisensteinSeriesUpperHalfPlane (x k.1) k.2) z := fun k => by
    have hp : AnalyticAt ℂ (fun x : Fin n → ℂ => x k.1) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k.1).analyticAt z
    have h := (analyticAtGt_55 (hz k.1) k.2).comp (f := fun x : Fin n → ℂ => x k.1) hp
    exact h
  exact analyticAtGtMvPolynomial _ z hg (F j)

omit F in
theorem filterNotEventually : MvPolynomialEvalCondition_4 := by
  intro n F p hp
  classical
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [Classical.not_imp] at hcon
  have hU : IsOpen {z : Fin n → ℂ | ∀ i, 0 < (z i).im} := by
    have e : {z : Fin n → ℂ | ∀ i, 0 < (z i).im} = ⋂ i, {z : Fin n → ℂ | 0 < (z i).im} := by ext; simp
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply i))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hp
  have hr0 : 0 < ε / 2 := by positivity
  have hclImpl : Metric.closedBall p (ε / 2) ⊆ {z : Fin n → ℂ | ∀ i, 0 < (z i).im} :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let Z : Set (Fin n → ℂ) := {z | z ∈ Metric.ball p (ε / 2) ∧ polynomialInProof_2 F z = 0}
  have hZImpl : ExpConditionCondition_2.AnalyticAtNhdsCondition_2 Z := by
    intro q
    by_cases hq : q ∈ Metric.closedBall p (ε / 2)
    · refine ⟨n, fun j w => polynomialInProof_2 F w j, fun j => analyticAtGtPolynomial_2 F (hclImpl hq) j,
        Eventually.of_forall fun ζ hζ => ⟨fun j => congrFun hζ.2 j, ?_⟩⟩
      filter_upwards [Metric.isOpen_ball.mem_nhds hζ.1] with ζ' h1 h2
      exact ⟨h1, funext h2⟩
    · refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq] with ζ h1 h2
      exact absurd (Metric.ball_subset_closedBall h2.1) h1
  obtain ⟨c0, hc0⟩ := ExpConditionCondition_2.logLeFinrank_2.pushNotInProof_24 n 0 0 Z Fin.elim0 (‖p‖ + ε / 2) 1 hZImpl one_pos
  let A : Set (Fin n → ℂ) := {z | z ∈ Metric.ball p (ε / 2) ∧ z ≠ p ∧ polynomialInProof_2 F z = 0 ∧ (Jm F z).det ≠ 0}
  have hA : A.Infinite := by
    intro hfin
    have h1 : ∀ᶠ z in 𝓝[≠] p, z ∉ A :=
      nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2.1 rfl)
    have h2 : ∀ᶠ z in 𝓝[≠] p, z ∈ Metric.ball p (ε / 2) := nhdsWithin_le_nhds (Metric.ball_mem_nhds p hr0)
    have h3 : ∀ᶠ z in 𝓝[≠] p, z ≠ p := self_mem_nhdsWithin
    obtain ⟨z, ⟨hz0Impl, distMvPolynomial⟩, hzAImpl, hzb, hPowEqPolynomial_2⟩ := (hcon.and_eventually (h1.and (h2.and h3))).exists
    exact hzAImpl ⟨hzb, hPowEqPolynomial_2, funext hz0Impl, distMvPolynomial⟩
  obtain ⟨s, hsA, hs⟩ := hA.exists_subset_card_eq (⌈c0⌉₊ + 1)
  have hcard : c0 * (1 : ℝ) ^ (1 : ℝ) < (s.card : ℝ) := by
    rw [hs, Real.one_rpow, mul_one]
    push_cast
    have := Nat.le_ceil c0
    linarith
  obtain ⟨q, hqs, hq⟩ := hc0 1 le_rfl Fin.elim0 s (fun ζ hζ => ⟨⟨(hsA hζ).1, (hsA hζ).2.2.1⟩,
      norm_le_of_mem_closedBall (Metric.ball_subset_closedBall (hsA hζ).1), fun _ => 0,
      fun u => u.1.elim0, fun l => l.elim0⟩) hcard
  obtain ⟨d, ζ, -, hQQ, hValueNonneg_2, hnc, logHeightLeFinrank, -⟩ := hq
  have hqA := hsA hqs
  have hiso := existsIsTranscendenceBasisCardinal F (hclImpl (Metric.ball_subset_closedBall hqA.1)) hqA.2.2.2
  rw [eventually_nhdsWithin_iff] at hiso
  have ht : Tendsto ζ (𝓝 0) (𝓝 q) := hValueNonneg_2 ▸ hQQ.continuousAt.tendsto
  apply hnc
  filter_upwards [ht.eventually hiso, logHeightLeFinrank] with t h1 h2
  by_contra hNeInProof
  exact h1 hNeInProof h2.1.2

end

end ModularOptimalSubvarieties.AntilipschitzWithE2MdifferentiableTheory

namespace ModularOptimalSubvarieties

theorem normalizedDerivOfComplexInProof : MvPolynomialEvalCondition_4 := ModularOptimalSubvarieties.AntilipschitzWithE2MdifferentiableTheory.filterNotEventually

end ModularOptimalSubvarieties
