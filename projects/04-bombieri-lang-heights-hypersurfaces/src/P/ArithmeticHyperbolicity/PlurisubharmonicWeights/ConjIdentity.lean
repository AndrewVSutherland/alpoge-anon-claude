import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_8.OfRealMemSlitPlaneHasDerivAtLogTheory

def continuousLinearMapConjCLE (p q : ℂ) : ℂ →L[ℝ] ℂ := p • ContinuousLinearMap.id ℝ ℂ + q • (conjCLE : ℂ →L[ℝ] ℂ)

theorem starRingEndIdentity_18 (p q h : ℂ) : continuousLinearMapConjCLE p q h = p * h + q * (starRingEnd ℂ) h := by
  simp [continuousLinearMapConjCLE]

theorem addIdentity_871 (p q p' q' : ℂ) : continuousLinearMapConjCLE p q + continuousLinearMapConjCLE p' q' = continuousLinearMapConjCLE (p + p') (q + q') := by
  ext1 h; simp only [add_apply, starRingEndIdentity_18]; ring

theorem mulIdentity_1011 (c p q : ℂ) : c • continuousLinearMapConjCLE p q = continuousLinearMapConjCLE (c * p) (c * q) := by
  ext1 h; simp only [smul_apply, starRingEndIdentity_18, smul_eq_mul]; ring

theorem fderivIdentity_20 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (continuousLinearMapConjCLE p q) z) : Arithmetic.Hyperbolic.endInProof_2 f z 1 = p := by
  simp only [Arithmetic.Hyperbolic.endInProof_2, h.fderiv, starRingEndIdentity_18, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem fderivIdentity_25 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (continuousLinearMapConjCLE p q) z) : Arithmetic.Hyperbolic.fderivInProof_2 f z 1 = q := by
  simp only [Arithmetic.Hyperbolic.fderivInProof_2, h.fderiv, starRingEndIdentity_18, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem hasFDerivAtInProof_2 {g : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt g d z) :
    HasFDerivAt g (continuousLinearMapConjCLE d 0) z := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext1 k; simp [starRingEndIdentity_18, mul_comm]

theorem hasFDerivAtGtStarRingEnd {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (continuousLinearMapConjCLE p q) z) :
    HasFDerivAt (fun t => (starRingEnd ℂ) (f t)) (continuousLinearMapConjCLE ((starRingEnd ℂ) q) ((starRingEnd ℂ) p)) z := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h).congr_fderiv ?_
  ext1 k; simp [starRingEndIdentity_18]; ring

theorem hasFDerivAtGtAdd {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (continuousLinearMapConjCLE p q) z)
    (hg : HasFDerivAt g (continuousLinearMapConjCLE p' q') z) :
    HasFDerivAt (fun t => f t * g t) (continuousLinearMapConjCLE (p * g z + f z * p') (q * g z + f z * q')) z := by
  refine (hf.mul hg).congr_fderiv ?_
  ext1 k; simp only [add_apply, smul_apply, starRingEndIdentity_18, smul_eq_mul]; ring

theorem hasFDerivAtGtMul {g f : ℂ → ℂ} {d p q z : ℂ} (hg : HasDerivAt g d (f z)) (hf : HasFDerivAt f (continuousLinearMapConjCLE p q) z) :
    HasFDerivAt (fun t => g (f t)) (continuousLinearMapConjCLE (d * p) (d * q)) z := by
  refine ((hasFDerivAtInProof_2 hg).comp z hf).congr_fderiv ?_
  ext1 k; simp only [ContinuousLinearMap.comp_apply, starRingEndIdentity_18, zero_mul, add_zero]; ring

theorem hasFDerivAtGtSum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {p q : ι → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (continuousLinearMapConjCLE (p i) (q i)) z) :
    HasFDerivAt (fun t => ∑ i ∈ s, f i t) (continuousLinearMapConjCLE (∑ i ∈ s, p i) (∑ i ∈ s, q i)) z := by
  refine (HasFDerivAt.fun_sum h).congr_fderiv ?_
  ext1 k; simp only [sum_apply, starRingEndIdentity_18, Finset.sum_add_distrib, Finset.sum_mul]

theorem hasFDerivAtGtStar {N : ℕ} {U Y : ℂ → Space N} {z : ℂ} (hU : DifferentiableAt ℂ U z)
    (hY : DifferentiableAt ℂ Y z) :
    HasFDerivAt (fun t => star (U t) ⬝ᵥ Y t)
      (continuousLinearMapConjCLE (star (U z) ⬝ᵥ deriv Y z) (star (deriv U z) ⬝ᵥ Y z)) z := by
  have hU' := hasDerivAt_pi.1 hU.hasDerivAt
  have hY' := hasDerivAt_pi.1 hY.hasDerivAt
  have := hasFDerivAtGtSum Finset.univ (f := fun i t => (starRingEnd ℂ) (U t i) * Y t i)
    (fun i _ => hasFDerivAtGtAdd (hasFDerivAtGtStarRingEnd (hasFDerivAtInProof_2 (hU' i)))
      (hasFDerivAtInProof_2 (hY' i)))
  convert this using 2 <;> simp [dotProduct, mul_comm]

theorem qEqStarRingEnd {F : ℂ → ℝ} {p q t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (continuousLinearMapConjCLE p q) t) :
    q = (starRingEnd ℂ) p := by
  have h1 : HasFDerivAt (fun s => ((F s : ℂ)).im) (Complex.imCLM.comp (continuousLinearMapConjCLE p q)) t :=
    Complex.imCLM.hasFDerivAt.comp t h
  have h2 : HasFDerivAt (fun s => ((F s : ℂ)).im) (0 : ℂ →L[ℝ] ℝ) t := by
    simp only [Complex.ofReal_im]; exact hasFDerivAt_const 0 t
  have h3 := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h3
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h3
  simp [starRingEndIdentity_18] at e1 e2
  apply Complex.ext <;> simp <;> linarith

def matrixInProof_510 : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • (Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM)

theorem matrixEqMul_87 (w h : ℂ) : matrixInProof_510 w h = 2 * (w * h).re := by
  simp [matrixInProof_510]

theorem arithmeticIdentity_55 {F : ℂ → ℝ} {p : ℂ → ℂ} {p₁ q₁ z : ℂ}
    (hF : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (F s : ℂ)) (continuousLinearMapConjCLE (p t) ((starRingEnd ℂ) (p t))) t)
    (hp : HasFDerivAt p (continuousLinearMapConjCLE p₁ q₁) z) : Arithmetic.Hyperbolic.fderivInProof F z 1 = q₁.re := by
  have hd : fderiv ℝ F =ᶠ[𝓝 z] fun t => matrixInProof_510 (p t) := by
    filter_upwards [hF] with t ht
    have h1 : HasFDerivAt (fun s => ((F s : ℂ)).re) (Complex.reCLM.comp (continuousLinearMapConjCLE (p t) ((starRingEnd ℂ) (p t)))) t :=
      Complex.reCLM.hasFDerivAt.comp t ht
    simp only [Complex.ofReal_re] at h1
    rw [h1.fderiv]
    ext1 h; simp [starRingEndIdentity_18, matrixEqMul_87]; ring
  have h2 : HasFDerivAt (fun t => matrixInProof_510 (p t)) (matrixInProof_510.comp (continuousLinearMapConjCLE p₁ q₁)) z :=
    matrixInProof_510.hasFDerivAt.comp z hp
  have h3 := (h2.congr_of_eventuallyEq hd).fderiv
  simp only [Arithmetic.Hyperbolic.fderivInProof, h3, ContinuousLinearMap.comp_apply, matrixEqMul_87, starRingEndIdentity_18,
    smul_eq_mul, mul_one, map_one, Complex.conj_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im]
  ring

theorem eNNRealEqSum {N : ℕ} (v : Space N) : ((Arithmetic.Hyperbolic.detIdentity v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [Arithmetic.Hyperbolic.detIdentity, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem starRingEndEqStar {N : ℕ} (u w : Space N) : (starRingEnd ℂ) (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
  simp [dotProduct, map_sum, mul_comm]

theorem arithmeticEqStar {N : ℕ} (y V : Space N) : ((Arithmetic.Hyperbolic.measurableEqCons y V : ℝ) : ℂ) =
    ((star y ⬝ᵥ y) * (star V ⬝ᵥ V) - (star y ⬝ᵥ V) * (star V ⬝ᵥ y)) / (star y ⬝ᵥ y) ^ 2 := by
  simp only [Arithmetic.Hyperbolic.measurableEqCons, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    eNNRealEqSum]
  rw [← Complex.conj_mul', starRingEndEqStar]; ring

theorem hasFDerivAtGtSub {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (continuousLinearMapConjCLE p q) z)
    (hg : HasFDerivAt g (continuousLinearMapConjCLE p' q') z) :
    HasFDerivAt (fun t => f t - g t) (continuousLinearMapConjCLE (p - p') (q - q')) z := by
  refine (hf.sub hg).congr_fderiv ?_
  ext1 k; simp only [sub_apply, starRingEndIdentity_18]; ring

theorem hasFDerivAtGtPow {f : ℂ → ℂ} {p q z : ℂ} (hf : HasFDerivAt f (continuousLinearMapConjCLE p q) z) (h0 : f z ≠ 0) :
    HasFDerivAt (fun t => (f t)⁻¹) (continuousLinearMapConjCLE (-(f z ^ 2)⁻¹ * p) (-(f z ^ 2)⁻¹ * q)) z :=
  hasFDerivAtGtMul (hasDerivAt_inv h0) hf

def conjIdentity {N : ℕ} (U Y : ℂ → Space N) (t : ℂ) : ℂ := star (U t) ⬝ᵥ Y t

theorem hasFDerivAtConjIdentity {N : ℕ} {U Y : ℂ → Space N} {t : ℂ} (hU : AnalyticAt ℂ U t) (hY : AnalyticAt ℂ Y t) :
    HasFDerivAt (conjIdentity U Y) (continuousLinearMapConjCLE (conjIdentity U (deriv Y) t) (conjIdentity (deriv U) Y t)) t :=
  hasFDerivAtGtStar hU.differentiableAt hY.differentiableAt

theorem arithmeticPos_2 {N : ℕ} {v : Space N} (hvImpl : v ≠ 0) : 0 < Arithmetic.Hyperbolic.detIdentity v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hvImpl
  have : 0 < ‖v i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

theorem conjIdentityNeZero {N : ℕ} {X : ℂ → Space N} {t : ℂ} (h : X t ≠ 0) : conjIdentity X X t ≠ 0 := by
  rw [conjIdentity, ← eNNRealEqSum]; exact_mod_cast (arithmeticPos_2 h).ne'

theorem hasFDerivAtGtAdd_2 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (continuousLinearMapConjCLE p q) z)
    (hg : HasFDerivAt g (continuousLinearMapConjCLE p' q') z) :
    HasFDerivAt (fun t => f t + g t) (continuousLinearMapConjCLE (p + p') (q + q')) z := by
  refine (hf.add hg).congr_fderiv ?_
  exact addIdentity_871 p q p' q'

theorem hasFDerivAtGt_2 (c z : ℂ) : HasFDerivAt (fun _ : ℂ => c) (continuousLinearMapConjCLE 0 0) z := by
  refine (hasFDerivAt_const c z).congr_fderiv ?_
  ext1 k; simp [starRingEndIdentity_18]

theorem hasFDerivAtGtStarRingEnd_2 {F : ℂ → ℝ} {p q r t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (continuousLinearMapConjCLE p q) t)
    (hr : p = r) : HasFDerivAt (fun s => (F s : ℂ)) (continuousLinearMapConjCLE r ((starRingEnd ℂ) r)) t := by
  rw [← hr, ← qEqStarRingEnd h]; exact h

theorem valueNonneg_9 {N : ℕ} (v : Space N) : 0 ≤ Arithmetic.Hyperbolic.detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem starLeMul {N : ℕ} (u w : Space N) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ Arithmetic.Hyperbolic.detIdentity u * Arithmetic.Hyperbolic.detIdentity w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)
  have e1 : (inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)) = star u ⬝ᵥ w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ v : Space N, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 = Arithmetic.Hyperbolic.detIdentity v := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e1] at h
  calc ‖star u ⬝ᵥ w‖ ^ 2 ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin N))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, e2, e2]

open Arithmetic.Hyperbolic in
theorem derivEqStar {N : ℕ} (X V : ℂ → Space N) (a : ℂ → ℂ) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (hClosedBallMembership : X z ≠ 0) :
    (detIdentity (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / detIdentity (X z)) • deriv X z) -
      measurableEqCons (X z) (V z) * detIdentity (deriv X z)) / detIdentity (X z) =
    ‖endInProof_2 (fun t => star (X t) ⬝ᵥ V t / detIdentity (X t)) z 1 - deriv a z‖ ^ 2 +
      fderivInProof (fun t => measurableEqCons (X t) (V t)) z 1 +
      ‖fderivInProof_2 (fun t => star (X t) ⬝ᵥ V t / detIdentity (X t)) z 1‖ ^ 2 +
      2 * (endInProof_2 (fun t => (measurableEqCons (X t) (V t) : ℂ)) z 1 * fderivInProof_2 (fun t => (Real.log (detIdentity (X t)) : ℂ)) z 1).re := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (detIdentity (X t) : ℂ)) = fun t => conjIdentity X V t * (conjIdentity X X t)⁻¹ := by
    funext t; rw [eNNRealEqSum, div_eq_mul_inv]; rfl
  have kInProof := conjIdentityNeZero hClosedBallMembership
  have hρ := hasFDerivAtConjIdentity hX hX
  have hi := hasFDerivAtGtPow hρ kInProof
  have hNatDegreeLeN := hasFDerivAtGtAdd (hasFDerivAtConjIdentity hX hV) hi
  rw [hP, fderivIdentity_20 hNatDegreeLeN, fderivIdentity_25 hNatDegreeLeN]
  have hL : (fun t => ((Real.log (detIdentity (X t)) : ℝ) : ℂ)) = fun t => Complex.log (conjIdentity X X t) := by
    funext t; rw [Complex.ofReal_log (valueNonneg_9 _), eNNRealEqSum]; rfl
  have hConjEqOfRealMemSlitPlane : conjIdentity X X z ∈ Complex.slitPlane := by
    rw [conjIdentity, ← eNNRealEqSum]; exact Complex.ofReal_mem_slitPlane.2 (arithmeticPos_2 hClosedBallMembership)
  have hDifferentiableOnStrictBound := hasFDerivAtGtMul (Complex.hasDerivAt_log hConjEqOfRealMemSlitPlane) hρ
  rw [hL, fderivIdentity_25 hDifferentiableOnStrictBound]
  set morGt_2 : ℂ → ℂ := fun t => ((conjIdentity X (deriv X) t * conjIdentity V V t + conjIdentity X X t * conjIdentity V (deriv V) t -
      conjIdentity X (deriv V) t * conjIdentity V X t - conjIdentity X V t * conjIdentity V (deriv X) t) * conjIdentity X X t -
      2 * (conjIdentity X X t * conjIdentity V V t - conjIdentity X V t * conjIdentity V X t) * conjIdentity X (deriv X) t) *
      ((conjIdentity X X t)⁻¹ * (conjIdentity X X t)⁻¹ * (conjIdentity X X t)⁻¹) with hpF
  have hSubIdentity_3 : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (measurableEqCons (X s) (V s) : ℂ))
      (continuousLinearMapConjCLE (morGt_2 t) ((starRingEnd ℂ) (morGt_2 t))) t := by
    filter_upwards [hX.eventually_analyticAt, hV.eventually_analyticAt,
      hX.continuousAt.eventually_ne hClosedBallMembership] with t algebraicClosureInProof_18 hTendstoIdentity continuousAtEventuallyNe
    have hHasFDerivAt := conjIdentityNeZero continuousAtEventuallyNe
    have hMaximalIdealEqIdeal := hasFDerivAtConjIdentity algebraicClosureInProof_18 algebraicClosureInProof_18
    have hitImpl := hasFDerivAtGtPow hMaximalIdealEqIdeal hHasFDerivAt
    have h := hasFDerivAtGtAdd (hasFDerivAtGtSub (hasFDerivAtGtAdd hMaximalIdealEqIdeal (hasFDerivAtConjIdentity hTendstoIdentity hTendstoIdentity))
      (hasFDerivAtGtAdd (hasFDerivAtConjIdentity algebraicClosureInProof_18 hTendstoIdentity) (hasFDerivAtConjIdentity hTendstoIdentity algebraicClosureInProof_18))) (hasFDerivAtGtAdd hitImpl hitImpl)
    have hfunImpl : (fun s => (measurableEqCons (X s) (V s) : ℂ)) = fun s => (conjIdentity X X s * conjIdentity V V s -
        conjIdentity X V s * conjIdentity V X s) * ((conjIdentity X X s)⁻¹ * (conjIdentity X X s)⁻¹) := by
      funext s; rw [arithmeticEqStar, div_eq_mul_inv, pow_two, mul_inv]; rfl
    rw [← hfunImpl] at h
    refine hasFDerivAtGtStarRingEnd_2 h ?_
    simp only [hpF]
    field_simp
    ring
  have hHasFDerivAtIdentity_5 : HasFDerivAt morGt_2 _ z :=
    hasFDerivAtGtAdd (hasFDerivAtGtSub (hasFDerivAtGtAdd (hasFDerivAtGtSub (hasFDerivAtGtSub (hasFDerivAtGtAdd_2
      (hasFDerivAtGtAdd (hasFDerivAtConjIdentity hX hX.deriv) (hasFDerivAtConjIdentity hV hV))
      (hasFDerivAtGtAdd hρ (hasFDerivAtConjIdentity hV hV.deriv)))
      (hasFDerivAtGtAdd (hasFDerivAtConjIdentity hX hV.deriv) (hasFDerivAtConjIdentity hV hX)))
      (hasFDerivAtGtAdd (hasFDerivAtConjIdentity hX hV) (hasFDerivAtConjIdentity hV hX.deriv))) hρ)
      (hasFDerivAtGtAdd (hasFDerivAtGtAdd (hasFDerivAtGt_2 2 z) (hasFDerivAtGtSub
        (hasFDerivAtGtAdd hρ (hasFDerivAtConjIdentity hV hV))
        (hasFDerivAtGtAdd (hasFDerivAtConjIdentity hX hV) (hasFDerivAtConjIdentity hV hX))))
        (hasFDerivAtConjIdentity hX hX.deriv)))
      (hasFDerivAtGtAdd (hasFDerivAtGtAdd hi hi) hi)
  rw [arithmeticIdentity_55 hSubIdentity_3 hHasFDerivAtIdentity_5, fderivIdentity_20 hSubIdentity_3.self_of_nhds]
  have hLEqOfRealRe : ∀ (L : ℝ) (E : ℂ), (L : ℂ) = E → L = E.re := fun L E h => by rw [← h, Complex.ofReal_re]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re := fun w => by rw [Complex.mul_conj']; norm_cast
  have h2 : ∀ w : ℂ, 2 * w.re = (w + (starRingEnd ℂ) w).re := fun w => by rw [Complex.add_conj]; simp
  have h4 : ∀ a b c d : ℂ, a.re + b.re + c.re + d.re = (a + b + c + d).re := fun a b c d => by simp
  rw [hn, hn, h2, h4]
  apply hLEqOfRealRe
  push_cast [eNNRealEqSum, arithmeticEqStar]
  simp only [hpF, conjIdentity, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, map_sub, map_add, map_mul, map_neg, map_inv₀, map_div₀, map_pow, map_ofNat, starRingEndEqStar,
    Complex.star_def, zero_mul, zero_add]
  have h0 : star (X z) ⬝ᵥ X z ≠ 0 := kInProof
  field_simp
  ring

open Arithmetic.Hyperbolic in
theorem starLeDeriv {N : ℕ} (X V : ℂ → Space N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (hClosedBallMembership : X z ≠ 0) :
    ‖fderivInProof_2 (fun t => star (X t) ⬝ᵥ V t / detIdentity (X t)) z 1‖ ^ 2 ≤ measurableEqCons (X z) (deriv X z) * measurableEqCons (X z) (V z) := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (detIdentity (X t) : ℂ)) = fun t => conjIdentity X V t * (conjIdentity X X t)⁻¹ := by
    funext t; rw [eNNRealEqSum, div_eq_mul_inv]; rfl
  have kInProof := conjIdentityNeZero hClosedBallMembership
  have hNatDegreeLeN := hasFDerivAtGtAdd (hasFDerivAtConjIdentity hX hV) (hasFDerivAtGtPow (hasFDerivAtConjIdentity hX hX) kInProof)
  rw [hP, fderivIdentity_25 hNatDegreeLeN]
  have hr : 0 < detIdentity (X z) := arithmeticPos_2 hClosedBallMembership
  have hρ : star (X z) ⬝ᵥ X z ≠ 0 := kInProof
  set u := deriv X z - (star (X z) ⬝ᵥ deriv X z / star (X z) ⬝ᵥ X z) • X z with hu
  set w := V z - (star (X z) ⬝ᵥ V z / star (X z) ⬝ᵥ X z) • X z with hw
  set q := conjIdentity (deriv X) V z * (conjIdentity X X z)⁻¹ +
    conjIdentity X V z * (-(conjIdentity X X z ^ 2)⁻¹ * conjIdentity (deriv X) X z) with hq
  have c1 : q * (detIdentity (X z) : ℂ) = star u ⬝ᵥ w := by
    simp only [hq, hu, hw, conjIdentity, eNNRealEqSum, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, starRingEndEqStar, Complex.star_def]
    field_simp
    ring
  have c2 : ((measurableEqCons (X z) (deriv X z) * detIdentity (X z) : ℝ) : ℂ) = ((detIdentity u : ℝ) : ℂ) := by
    push_cast [eNNRealEqSum, arithmeticEqStar]
    simp only [hu, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, starRingEndEqStar, Complex.star_def]
    field_simp
    ring
  have c3Impl : ((measurableEqCons (X z) (V z) * detIdentity (X z) : ℝ) : ℂ) = ((detIdentity w : ℝ) : ℂ) := by
    push_cast [eNNRealEqSum, arithmeticEqStar]
    simp only [hw, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, starRingEndEqStar, Complex.star_def]
    field_simp
    ring
  have k1Impl : ‖q‖ * detIdentity (X z) = ‖star u ⬝ᵥ w‖ := by
    rw [← c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have k2Impl : measurableEqCons (X z) (deriv X z) * detIdentity (X z) = detIdentity u := by exact_mod_cast c2
  have k3 : measurableEqCons (X z) (V z) * detIdentity (X z) = detIdentity w := by exact_mod_cast c3Impl
  have cs := starLeMul u w
  rw [← k1Impl, ← k2Impl, ← k3] at cs
  have h5 : ‖q‖ ^ 2 * detIdentity (X z) ^ 2 ≤ (measurableEqCons (X z) (deriv X z) * measurableEqCons (X z) (V z)) * detIdentity (X z) ^ 2 := by
    nlinarith [cs]
  exact le_of_mul_le_mul_right h5 (by positivity)

end Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_8.OfRealMemSlitPlaneHasDerivAtLogTheory
