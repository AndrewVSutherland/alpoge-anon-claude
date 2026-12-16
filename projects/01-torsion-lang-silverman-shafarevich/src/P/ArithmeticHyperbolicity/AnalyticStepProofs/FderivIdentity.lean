import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Complex Filter Topology

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

private def arithmeticHyperbolic_15 (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (u w : Space n) : ℂ :=
  ((B u w + B (I • u) (I • w) : ℝ) : ℂ) / 4 + I * ((B (I • u) w - B u (I • w) : ℝ) : ℂ) / 4

private theorem addIdentity_709 (c : ℂ) (u : Space n) :
    c • u = c.re • u + c.im • (I • u) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp; ring

private theorem lamSubmoduleIdentity_3 (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (u₁ lamSubmodule w : Space n) :
    arithmeticHyperbolic_15 B (u₁ + lamSubmodule) w = arithmeticHyperbolic_15 B u₁ w + arithmeticHyperbolic_15 B lamSubmodule w := by
  simp only [arithmeticHyperbolic_15, smul_add, map_add, add_apply]
  push_cast; ring

private theorem addIdentity_999 (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (u w₁ w₂ : Space n) :
    arithmeticHyperbolic_15 B u (w₁ + w₂) = arithmeticHyperbolic_15 B u w₁ + arithmeticHyperbolic_15 B u w₂ := by
  simp only [arithmeticHyperbolic_15, smul_add, map_add]
  push_cast; ring

private theorem starRingEndIdentity_16 (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (c : ℂ) (u w : Space n) :
    arithmeticHyperbolic_15 B (c • u) w = (starRingEnd ℂ) c * arithmeticHyperbolic_15 B u w := by
  have h1 := addIdentity_709 c u
  have h2 : I • (c • u) = c.re • (I • u) + (-c.im) • u := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [arithmeticHyperbolic_15, arithmeticHyperbolic_15, h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem mulIdentity_1030 (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (c : ℂ) (u w : Space n) :
    arithmeticHyperbolic_15 B u (c • w) = c * arithmeticHyperbolic_15 B u w := by
  have h1 := addIdentity_709 c w
  have h2 : I • (c • w) = c.re • (I • w) + (-c.im) • w := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [arithmeticHyperbolic_15, arithmeticHyperbolic_15, h2, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem starRingEndIdentity_19 (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (hB : ∀ u w, B u w = B w u)
    (u w : Space n) : arithmeticHyperbolic_15 B w u = (starRingEnd ℂ) (arithmeticHyperbolic_15 B u w) := by
  simp only [arithmeticHyperbolic_15]
  rw [hB w u, hB (I • w) (I • u), hB (I • w) u, hB w (I • u)]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> simp
  ring

private theorem starIdentity_58 (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (v : Space n) :
    arithmeticHyperbolic_15 B v v = star v ⬝ᵥ (Matrix.of fun j k => arithmeticHyperbolic_15 B (Pi.single j 1) (Pi.single k 1)).mulVec v := by
  have hvImpl : v = ∑ j, v j • (Pi.single j 1 : Space n) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  let L : Space n →+ ℂ := AddMonoidHom.mk' (fun u => arithmeticHyperbolic_15 B u v) (lamSubmoduleIdentity_3 B · · v)
  let R : Space n → Space n →+ ℂ := fun u => AddMonoidHom.mk' (arithmeticHyperbolic_15 B u) (addIdentity_999 B u)
  have hL : arithmeticHyperbolic_15 B v v = ∑ j, (starRingEnd ℂ) (v j) * arithmeticHyperbolic_15 B (Pi.single j 1) v := by
    change L v = _
    conv_lhs => rw [hvImpl]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => starRingEndIdentity_16 B _ _ _
  have hR : ∀ j, arithmeticHyperbolic_15 B (Pi.single j 1) v = ∑ k, v k * arithmeticHyperbolic_15 B (Pi.single j 1) (Pi.single k 1) := by
    intro j
    change R _ v = _
    conv_lhs => rw [hvImpl]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => mulIdentity_1030 B _ _ _
  rw [hL]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem isHermitianEqStar (n : ℕ) (f : Space n → ℝ) (y : Space n) (hf : ContDiffAt ℝ 2 f y) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ∀ v, fderivInProof f y v = (star v ⬝ᵥ H.mulVec v).re := by
  set B := fderiv ℝ (fderiv ℝ f) y with hBdefImpl
  have hsymm : ∀ u w, B u w = B w u := by
    have := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    exact fun u w => this u w
  refine ⟨Matrix.of fun j k => arithmeticHyperbolic_15 B (Pi.single j 1) (Pi.single k 1), ?_, fun v => ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [starRingEndIdentity_19 B hsymm]
    simp
  · rw [← starIdentity_58]
    simp [arithmeticHyperbolic_15, fderivInProof, hBdefImpl]

private theorem fderivIdentity_78 (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E) (hf : ContDiffAt ℝ 2 f (g y)) (hg : AnalyticAt ℂ g y) :
    fderivInProof (f ∘ g) y v = fderivInProof f (g y) (fderiv ℂ g y v) := by
  have hfE : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f (g x) :=
    hg.continuousAt.eventually ((hf.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have hgEImpl : ∀ᶠ x in 𝓝 y, AnalyticAt ℂ g x := hg.eventually_analyticAt
  have hD : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun x =>
      (fderiv ℝ f (g x)).comp ((fderiv ℂ g x).restrictScalars ℝ) := by
    filter_upwards [hfE, hgEImpl] with x hx hgx
    have hgd := hgx.differentiableAt
    rw [fderiv_comp x hx (hgd.restrictScalars ℝ), hgd.fderiv_restrictScalars ℝ]
  have hc : HasFDerivAt (fun x => fderiv ℝ f (g x))
      ((fderiv ℝ (fderiv ℝ f) (g y)).comp ((fderiv ℂ g y).restrictScalars ℝ)) y := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (g y) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp y (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd : HasFDerivAt (fun x => (fderiv ℂ g x).restrictScalars ℝ)
      (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).comp
        (fderiv ℂ (fderiv ℂ g) y)).restrictScalars ℝ) y :=
    (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).hasFDerivAt).comp y
      hg.fderiv.differentiableAt.hasFDerivAt).restrictScalars ℝ
  unfold fderivInProof
  rw [hD.fderiv_eq.trans (hc.clm_comp hd).fderiv]
  simp [smul_smul]
  ring

private theorem fderivEqDeriv_8 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ)
    (f : E → ℝ) (y v : E) (hf : ContDiffAt ℝ 2 f y) (hχ : ContDiffAt ℝ 2 χ (f y)) :
    fderivInProof (χ ∘ f) y v =
      deriv χ (f y) * fderivInProof f y v + deriv (deriv χ) (f y) * ‖endInProof_2 (fun z => (f z : ℂ)) y v‖ ^ 2 := by
  have hDifferentiableAtIdentity_5 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hDifferentiableAtIdentity_2 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ χ (f x) :=
    hf.continuousAt.eventually ((hχ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num))
  have heq : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 y] fun x => deriv χ (f x) • fderiv ℝ f x := by
    filter_upwards [hDifferentiableAtIdentity_5, hDifferentiableAtIdentity_2] with x hx hx'
    exact (hx'.hasDerivAt.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDifferentiableAtEqBy_2 : DifferentiableAt ℝ (deriv χ) (f y) := by
    have h1 := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun x => deriv χ (f x)) (deriv (deriv χ) (f y) • fderiv ℝ f y) y :=
    hDifferentiableAtEqBy_2.hasDerivAt.comp_hasFDerivAt y (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (χ ∘ f)) y = deriv χ (f y) • fderiv ℝ (fderiv ℝ f) y +
      (deriv (deriv χ) (f y) • fderiv ℝ f y).smulRight (fderiv ℝ f y) := by
    rw [heq.fderiv_eq]
    exact (hc.smul hd.hasFDerivAt).fderiv
  have hdel : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hn : ‖endInProof_2 (fun z => (f z : ℂ)) y v‖ ^ 2 =
      ((fderiv ℝ f y v) ^ 2 + (fderiv ℝ f y (I • v)) ^ 2) / 4 := by
    rw [endInProof_2, hdel, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hn, fderivInProof, fderivInProof, h2]
  simp
  ring

private def spaceInProof_16 (n : ℕ) : Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (Space n) ℂ ℝ).flip
    (ContinuousLinearMap.proj (R := ℝ) i)).comp ((innerSL ℝ (E := ℂ)).comp (ContinuousLinearMap.proj (R := ℝ) i))

private theorem spaceEqInner (n : ℕ) (y v : Space n) :
    spaceInProof_16 n y v = ∑ i, 2 * inner ℝ (y i) (v i) := by
  simp [spaceInProof_16]

private theorem hasFDerivAtDetIdentity (n : ℕ) (y : Space n) : HasFDerivAt detIdentity (spaceInProof_16 n y) y := by
  have h : HasFDerivAt (fun z : Space n => ∑ i, ‖z i‖ ^ 2)
      (∑ i : Fin n, (2 • innerSL ℝ (y i)).comp (ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ => by
      have := (hasStrictFDerivAt_norm_sq (y i)).hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt
      exact this
  refine (show HasFDerivAt detIdentity _ y from h).congr_fderiv ?_
  ext v
  simp [spaceInProof_16, mul_add]

private theorem fderivEqDetIdentity_2 (n : ℕ) (y v : Space n) :
    fderivInProof detIdentity y v = detIdentity v ∧ endInProof_2 (fun z => (detIdentity z : ℂ)) y v = star y ⬝ᵥ v := by
  have hd : fderiv ℝ detIdentity = spaceInProof_16 n := funext fun z => (hasFDerivAtDetIdentity n z).fderiv
  constructor
  · rw [fderivInProof, hd, ContinuousLinearMap.fderiv, spaceEqInner, spaceEqInner, detIdentity]
    simp only [real_inner_self_eq_norm_sq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hc : fderiv ℝ (fun z => (detIdentity z : ℂ)) y = ofRealCLM.comp (spaceInProof_16 n y) :=
      (ofRealCLM.hasFDerivAt.comp y (hasFDerivAtDetIdentity n y)).fderiv
    rw [endInProof_2, hc]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, spaceEqInner, dotProduct,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.inner, RCLike.star_def]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;> simp <;> ring

theorem fderivIdentity_23 : SpaceContDiffAtCondition :=
  ⟨isHermitianEqStar, fderivIdentity_78, fderivEqDeriv_8, fderivEqDetIdentity_2⟩

end Arithmetic.Hyperbolic
