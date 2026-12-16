import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Arithmetic.Hyperbolic.HasFiniteIntegralAemeasurableFunTheory

variable {n : ℕ}

private lemma contDiffGtMul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {u θ : Space n → 𝔸} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Ω) : ContDiff ℝ ∞ fun y => u y * θ y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact (hu.contDiffAt (mvPowerSeriesPderiv.mem_nhds hy)).mul hθ.contDiffAt
  · have h0 : θ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hs h))
    have : (fun y => u y * θ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

private lemma unfoldFderivEq {f g : Space n → ℝ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    fderivInProof f y v = fderivInProof g y v := by
  unfold fderivInProof
  rw [h.fderiv.fderiv_eq]

private lemma fderivEqEq {f g : Space n → ℂ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    endInProof_2 f y v = endInProof_2 g y v := by
  unfold endInProof_2
  rw [h.fderiv_eq]

private lemma fderivIdentity_49 {f g : Space n → ℂ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    fderivInProof_2 f y v = fderivInProof_2 g y v := by
  unfold fderivInProof_2
  rw [h.fderiv_eq]

private def fderivInProof_3 (u : Space n → ℝ) (y v : Space n) : ℂ :=
  ((fderiv ℝ u y v : ℂ) - I * (fderiv ℝ u y (I • v) : ℂ)) / 2

private lemma fderivIdentity_115 {u : Space n → ℝ} {y : Space n} (hu : DifferentiableAt ℝ u y) (v : Space n) :
    endInProof_2 (fun z => (u z : ℂ)) y v = fderivInProof_3 u y v := by
  have : fderiv ℝ (fun z => (u z : ℂ)) y = ofRealCLM.comp (fderiv ℝ u y) :=
    (ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
  simp [endInProof_2, fderivInProof_3, this]

private lemma mulEqAdd_8 {f g : Space n → ℂ} {y : Space n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : Space n) :
    endInProof_2 (fun z => f z * g z) y v = endInProof_2 f y v * g y + f y * endInProof_2 g y v := by
  have : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := fderiv_mul hf hg
  simp only [endInProof_2, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma expIdentity_307 {u : Space n → ℝ} {y : Space n} (hu : DifferentiableAt ℝ u y) (v : Space n) :
    endInProof_2 (fun z => (Real.exp (u z) : ℂ)) y v = Real.exp (u y) * fderivInProof_3 u y v := by
  rw [fderivIdentity_115 (hu.exp) v]
  have : fderiv ℝ (fun z => Real.exp (u z)) y = Real.exp (u y) • fderiv ℝ u y := by
    simpa using (hu.hasFDerivAt.exp).fderiv
  simp only [fderivInProof_3, this, ContinuousLinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma fderivIdentity_72 {u w : Space n → ℝ} {y : Space n} (hu : DifferentiableAt ℝ u y)
    (hw : DifferentiableAt ℝ w y) (v : Space n) : fderivInProof_3 (fun z => u z - w z) y v = fderivInProof_3 u y v - fderivInProof_3 w y v := by
  have : fderiv ℝ (fun z => u z - w z) y = fderiv ℝ u y - fderiv ℝ w y := fderiv_sub hu hw
  simp only [fderivInProof_3, this, ContinuousLinearMap.sub_apply, ofReal_sub]
  ring

private lemma memLpInProof_6 {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) < ⊤) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  have e : ∀ y, ‖‖f y‖ ^ 2‖ₑ = ENNReal.ofReal (‖f y‖ ^ 2) := fun y => Real.enorm_eq_ofReal (by positivity)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrableInProof_21 {f : Space n → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ y, 0 ≤ f y) (h : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) : Integrable f := by
  refine ⟨hf, ?_⟩
  have e : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) := fun y => Real.enorm_eq_ofReal (h0 y)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrableGtMul_5 {f g : Space n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable fun y => f y * g y :=
  hf.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hgs)

private lemma normLeDetIdentity_2 (v : Space n) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have h0 : 0 ≤ detIdentity v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := by gcongr
    _ = detIdentity v := Real.sq_sqrt h0

private lemma fderivLeOpNorm (f : Space n → ℝ) (y v : Space n) :
    |fderivInProof f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * detIdentity v / 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ f) y v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ :=
    (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 : ‖fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ := by
    have := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
    simpa [norm_smul] using this
  have h3 := normLeDetIdentity_2 v
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := norm_nonneg _
  unfold fderivInProof
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma fderivEqZero_15 (f : Space n → ℝ) (y : Space n) : fderivInProof f y 0 = 0 := by
  simp [fderivInProof]

private lemma continuousGtFderiv_3 {u : Space n → ℝ} (hu : ContDiff ℝ ∞ u) (v : Space n) :
    Continuous fun y => fderivInProof_3 u y v := by
  have h := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ u y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ u y (I • v) := h.clm_apply continuous_const
  exact ((continuous_ofReal.comp h1).sub (continuous_const.mul (continuous_ofReal.comp h2))).div_const 2

private lemma continuousGt_29 {θ : Space n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : Space n) :
    Continuous fun y => endInProof_2 θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ θ y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ θ y (I • v) := h.clm_apply continuous_const
  exact (h1.sub (continuous_const.mul h2)).div_const 2

private lemma hasCompactSupportGt {θ : Space n → ℂ} (hθ : HasCompactSupport θ) (v : Space n) :
    HasCompactSupport fun y => endInProof_2 θ y v := by
  have h := hθ.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : Space n →L[ℝ] ℂ => (L v - I * L (I • v)) / 2) (by simp)

private lemma continuousGtFderiv_4 {u : Space n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun p : Space n × Space n => fderivInProof u p.1 p.2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := h1.continuous_fderiv (by simp)
  unfold fderivInProof
  have a : Continuous fun p : Space n × Space n => fderiv ℝ (fderiv ℝ u) p.1 p.2 p.2 :=
    ((h2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have b : Continuous fun p : Space n × Space n => fderiv ℝ (fderiv ℝ u) p.1 (I • p.2) (I • p.2) :=
    ((h2.comp continuous_fst).clm_apply (continuous_snd.const_smul I)).clm_apply
      (continuous_snd.const_smul I)
  exact (a.add b).div_const 4

private lemma continuousDetIdentity : Continuous (detIdentity : Space n → ℝ) := by
  unfold detIdentity
  fun_prop

private lemma sumBound_37 (a b : Space n) : ‖∑ j, a j * b j‖ ^ 2 ≤ detIdentity a * detIdentity b := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = detIdentity a * detIdentity b := rfl

theorem eNNRealBound_24 (hW : SpaceContDiffCondition) {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω)
    {φ₀ φ ψ : Space n → ℝ} (contDiffOnInProof_11 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ fderivInProof φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hBallMembership_4 : ∀ y ∈ Ω, ∀ v, fderivInProof φ₀ y v + 2 * detIdentity (fun j => endInProof_2 (fun z => (ψ z : ℂ)) y (tendstoGtAtTop_3 j)) * detIdentity v ≤
      fderivInProof φ y v)
    {C : Set (Space n)} (hC : IsCompact C) (hCInclusion : C ⊆ Ω)
    {χ : Space n → ℝ} (hχ : ContDiffHasCompactSupportCondition Ω fun z => (χ z : ℂ)) (hOneIdentity_22 : ∀ᶠ z in 𝓝ˢ C, χ z = 1)
    (α : Space n → Space n) (t : Space n → ℂ) (γ : Fin n → Fin n → Space n → ℂ)
    (hα : AEStronglyMeasurable α volume) (ht : AEStronglyMeasurable t volume)
    (hγ : ∀ j k, AEStronglyMeasurable (γ j k) volume)
    (hValueEqZero_53 : ∀ y ∉ C, α y = 0) (hValueEqZero_37 : ∀ y ∉ C, t y = 0) (hValueEqZero_51 : ∀ y ∉ C, ∀ j k, γ j k y = 0)
    (eNNRealOfReal_10 : ∫⁻ y, ENNReal.ofReal (detIdentity (α y)) < ⊤) (eNNRealOfReal_9 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2) < ⊤)
    (eNNRealOfReal_13 : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2) < ⊤)
    (hT : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∫ y, (∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k))) :
    ∫⁻ y, ENNReal.ofReal (fderivInProof φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
  classical
  obtain ⟨hχs, hasCompactSupportInProof_8, hUMembership_2⟩ := hχ
  have hsupp : Function.support (fun z => (χ z : ℂ)) = Function.support χ := by
    ext z; simp
  have hAdjoinRootEqCoeff : ContDiff ℝ ∞ χ := by
    have := (Complex.reCLM.contDiff (n := ∞)).comp hχs
    simpa [Function.comp_def] using this
  have hTsupportEqBy_2 : tsupport χ ⊆ Ω := by
    simpa [tsupport, hsupp] using hUMembership_2
  set spaceInProof_42 : Space n → ℝ := fun y => φ y * χ y with hφt
  set hMapNegIdentity : Space n → ℝ := fun y => ψ y * χ y with hAddEqSubmodule
  have hContDiffIdentity_3 : ContDiff ℝ ∞ spaceInProof_42 := contDiffGtMul mvPowerSeriesPderiv hφ hAdjoinRootEqCoeff hTsupportEqBy_2
  have hContDiffIdentity_5 : ContDiff ℝ ∞ hMapNegIdentity := contDiffGtMul mvPowerSeriesPderiv hψ hAdjoinRootEqCoeff hTsupportEqBy_2
  have hDifferentiableAtEqDifferentiable_2 : ∀ y, DifferentiableAt ℝ spaceInProof_42 y := fun y => (hContDiffIdentity_3.differentiable (by simp)).differentiableAt
  have hdψ : ∀ y, DifferentiableAt ℝ hMapNegIdentity y := fun y => (hContDiffIdentity_5.differentiable (by simp)).differentiableAt
  have hloc : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => hOneIdentity_22.filter_mono (nhds_le_nhdsSet hy)
  have hEqInProof_44 : ∀ y ∈ C, spaceInProof_42 =ᶠ[𝓝 y] φ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hφt, hz]
  have hLamMembership_2 : ∀ y ∈ C, hMapNegIdentity =ᶠ[𝓝 y] ψ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hAddEqSubmodule, hz]
  have incInProof : ∀ y ∈ C, spaceInProof_42 y = φ y := fun y hy => (hEqInProof_44 y hy).eq_of_nhds
  have incInProof_2 : ∀ y ∈ C, hMapNegIdentity y = ψ y := fun y hy => (hLamMembership_2 y hy).eq_of_nhds
  set d : Fin n → Space n → ℂ := fun j y => fderivInProof_3 spaceInProof_42 y (tendstoGtAtTop_3 j) - fderivInProof_3 hMapNegIdentity y (tendstoGtAtTop_3 j) with hd
  have hdc : ∀ j, Continuous (d j) := fun j =>
    (continuousGtFderiv_3 hContDiffIdentity_3 (tendstoGtAtTop_3 j)).sub (continuousGtFderiv_3 hContDiffIdentity_5 (tendstoGtAtTop_3 j))
  set β : Space n → ℂ := fun y => ∑ j, α y j * d j y - t y * (Real.exp (hMapNegIdentity y) : ℂ) with hβ
  have logHeightBound : ∀ f : Space n → ℝ, Continuous f → ∃ M, ∀ y ∈ C, |f y| ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩
  have hAEStronglyMeasurableIdentity : ∀ j, AEStronglyMeasurable (fun y => α y j) volume := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have hsingle : ∀ (v : Space n) j, ‖v j‖ ^ 2 ≤ detIdentity v := fun v j =>
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  have hDetIdentityEqSumNonneg : ∀ v : Space n, 0 ≤ detIdentity v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hHouseEqBy_2 : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    memLpInProof_6 (hAEStronglyMeasurableIdentity j) (lt_of_le_of_lt
      (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hsingle (α y) j)) eNNRealOfReal_10)
  have hmt : MemLp t 2 := memLpInProof_6 ht eNNRealOfReal_9
  have hMemLpIdentity_4 : ∀ j k, MemLp (γ j k) 2 := fun j k => memLpInProof_6 (hγ j k) (eNNRealOfReal_13 j k)
  have hIndepEqMono_2 : Integrable fun y => detIdentity (α y) :=
    integrableInProof_21 (continuousDetIdentity.comp_aestronglyMeasurable hα) (fun y => hDetIdentityEqSumNonneg _) eNNRealOfReal_10
  have hCardBound_14 : Integrable fun y => ‖t y‖ ^ 2 :=
    integrableInProof_21 (ht.norm.pow 2) (fun y => by positivity) eNNRealOfReal_9
  have hIntegrableIdentity_4 : ∀ j k, Integrable fun y => ‖γ j k y‖ ^ 2 := fun j k =>
    integrableInProof_21 ((hγ j k).norm.pow 2) (fun y => by positivity) (eNNRealOfReal_13 j k)
  obtain ⟨AlgebraicNumbersMatrixIntermediate, hMdImpl⟩ := logHeightBound (fun y => ∑ j, ‖d j y‖) (continuous_finsetSum _ fun j _ => (hdc j).norm)
  obtain ⟨linearEquivOfLinearMap_2, hMatrixDistinct⟩ := logHeightBound (fun y => Real.exp (hMapNegIdentity y)) (Real.continuous_exp.comp hContDiffIdentity_5.continuous)
  set M' : ℝ := max (max AlgebraicNumbersMatrixIntermediate linearEquivOfLinearMap_2) 0 with hM'
  have hLogEqBy_3 : ∀ y, ‖β y‖ ≤ M' * (∑ j, ‖α y j‖ + ‖t y‖) := by
    intro y
    by_cases hy : y ∈ C
    · have h1 : ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (hMapNegIdentity y) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq (by simp))) ?_)
        simp [abs_of_pos (Real.exp_pos _)]
      have hd' : ∀ j, ‖d j y‖ ≤ M' := fun j => by
        have := hMdImpl y hy
        have h2 : ‖d j y‖ ≤ ∑ i, ‖d i y‖ :=
          Finset.single_le_sum (f := fun i => ‖d i y‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        have h3 : ∑ i, ‖d i y‖ ≤ |∑ i, ‖d i y‖| := le_abs_self _
        have : AlgebraicNumbersMatrixIntermediate ≤ M' := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have heImpl : Real.exp (hMapNegIdentity y) ≤ M' := by
        have := hMatrixDistinct y hy
        rw [abs_of_pos (Real.exp_pos _)] at this
        exact this.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      calc ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (hMapNegIdentity y) := h1
        _ ≤ ∑ j, ‖α y j‖ * M' + ‖t y‖ * M' := by
          gcongr with j
          exact hd' j
        _ = M' * (∑ j, ‖α y j‖ + ‖t y‖) := by rw [← Finset.sum_mul]; ring
    · have : β y = 0 := by simp [hβ, hValueEqZero_53 y hy, hValueEqZero_37 y hy]
      rw [this, norm_zero]
      have : 0 ≤ M' := le_max_right _ _
      positivity
  have hMulBound_34 : AEStronglyMeasurable β volume := by
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun j y => α y j * d j y) _ fun j _ => ?_).sub ?_
    · exact (hAEStronglyMeasurableIdentity j).mul (hdc j).aestronglyMeasurable
    · exact ht.mul (continuous_ofReal.comp (Real.continuous_exp.comp hContDiffIdentity_5.continuous)).aestronglyMeasurable
  have hDepIdentity_5 : MemLp β 2 := by
    have hg : MemLp (fun y => M' * (∑ j, ‖α y j‖ + ‖t y‖)) 2 :=
      ((memLp_finsetSum _ fun j _ => (hHouseEqBy_2 j).norm).add hmt.norm).const_mul M'
    refine hg.of_le hMulBound_34 (Eventually.of_forall fun y => (hLogEqBy_3 y).trans (le_of_eq ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ M' := le_max_right _ _
    positivity
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ C := fun y hy hyCImpl => by
    have := hR hyCImpl
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hE : ContDiff ℝ ∞ fun y => (Real.exp (spaceInProof_42 y - hMapNegIdentity y) : ℂ) := by
    have := ofRealCLM.contDiff.comp ((hContDiffIdentity_3.sub hContDiffIdentity_5).exp)
    simpa [Function.comp_def] using this
  have hIntegralEqSum : ∀ θ, ContDiffHasCompactSupportCondition univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) := by
    intro θ hθ
    obtain ⟨hθs, hPolynomialEqZero_3, -⟩ := hθ
    set ϑ : Space n → ℂ := fun y => (χ y : ℂ) * (θ y * (Real.exp (spaceInProof_42 y - hMapNegIdentity y) : ℂ)) with hValuePos_4
    have hMulRightIdentity : ContDiffHasCompactSupportCondition Ω ϑ :=
      ⟨hχs.mul (hθs.mul hE), hasCompactSupportInProof_8.mul_right, (tsupport_mul_subset_left).trans hUMembership_2⟩
    have colIdentityMemValuationSubring : ∀ y, (∑ j, α y j * endInProof_2 ϑ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) + θ y * ∑ j, α y j * d j y := by
      intro y
      by_cases hy : y ∈ C
      · have logHeightLeFinrank : ϑ =ᶠ[𝓝 y] fun z => θ z * (Real.exp (spaceInProof_42 z - hMapNegIdentity z) : ℂ) := by
          filter_upwards [hloc y hy] with z hz
          simp [hValuePos_4, hz]
        have hDifferentiableAtEqDifferentiable : DifferentiableAt ℝ θ y := (hθs.differentiable (by simp)).differentiableAt
        have detFinThree_13 : DifferentiableAt ℝ (fun z => (Real.exp (spaceInProof_42 z - hMapNegIdentity z) : ℂ)) y :=
          (hE.differentiable (by simp)).differentiableAt
        have hdel : ∀ j, endInProof_2 ϑ y (tendstoGtAtTop_3 j) = endInProof_2 θ y (tendstoGtAtTop_3 j) * (Real.exp (spaceInProof_42 y - hMapNegIdentity y) : ℂ) +
            θ y * ((Real.exp (spaceInProof_42 y - hMapNegIdentity y) : ℂ) * d j y) := by
          intro j
          rw [fderivEqEq logHeightLeFinrank, mulEqAdd_8 hDifferentiableAtEqDifferentiable detFinThree_13,
            expIdentity_307 (u := fun z => spaceInProof_42 z - hMapNegIdentity z) ((hDifferentiableAtEqDifferentiable_2 y).sub (hdψ y)), fderivIdentity_72 (hDifferentiableAtEqDifferentiable_2 y) (hdψ y)]
        have hOneLeMul_5 : (Real.exp (spaceInProof_42 y - hMapNegIdentity y) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add, incInProof y hy, incInProof_2 y hy]
          simp
        simp only [hdel, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) + θ y * (α y j * d j y)) * hOneLeMul_5
      · simp [hValueEqZero_53 y hy]
    have BinaryPolynomialImpl : ∀ y, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = t y * θ y * (Real.exp (hMapNegIdentity y) : ℂ) := by
      intro y
      by_cases hy : y ∈ C
      · have h1 : χ y = 1 := (hloc y hy).self_of_nhds
        have h2 : (Real.exp (spaceInProof_42 y - hMapNegIdentity y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
            (Real.exp (hMapNegIdentity y) : ℂ) := by
          rw [← ofReal_mul, ← Real.exp_add, incInProof y hy, incInProof_2 y hy]
          congr 2
          ring
        simp only [hValuePos_4, h1, ofReal_one, one_mul]
        linear_combination (t y * θ y) * h2
      · simp [hValueEqZero_37 y hy]
    have key : ∫ y, (∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) + θ y * ∑ j, α y j * d j y) =
        ∫ y, t y * θ y * (Real.exp (hMapNegIdentity y) : ℂ) := by
      have := hT ϑ hMulRightIdentity
      rwa [integral_congr_ae (Eventually.of_forall colIdentityMemValuationSubring), integral_congr_ae (Eventually.of_forall BinaryPolynomialImpl)] at this
    have SubDegCondition : Integrable fun y => ∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j) :=
      integrable_finsetSum _ fun j _ =>
        integrableGtMul_5 (hHouseEqBy_2 j) (continuousGt_29 hθs _) (hasCompactSupportGt hPolynomialEqZero_3 _)
    have countInProof : Integrable fun y => θ y * ∑ j, α y j * d j y := by
      have : (fun y => θ y * ∑ j, α y j * d j y) = fun y => ∑ j, α y j * (θ y * d j y) := by
        funext y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun j _ =>
        integrableGtMul_5 (hHouseEqBy_2 j) (hθs.continuous.mul (hdc j)) hPolynomialEqZero_3.mul_right
    have matrixFromBlocks : Integrable fun y => t y * θ y * (Real.exp (hMapNegIdentity y) : ℂ) := by
      have : (fun y => t y * θ y * (Real.exp (hMapNegIdentity y) : ℂ)) =
          fun y => t y * (θ y * (Real.exp (hMapNegIdentity y) : ℂ)) := by
        funext y; ring
      rw [this]
      exact integrableGtMul_5 hmt
        (hθs.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp hContDiffIdentity_5.continuous)))
        hPolynomialEqZero_3.mul_right
    have hMulEqOne_8 : (fun y => β y * θ y) =
        fun y => θ y * ∑ j, α y j * d j y - t y * θ y * (Real.exp (hMapNegIdentity y) : ℂ) := by
      funext y
      simp only [hβ]
      ring
    rw [hMulEqOne_8, integral_sub countInProof matrixFromBlocks, ← key, integral_add SubDegCondition countInProof]
    ring
  have hIntegralIdentity_6 : ∀ θ, ContDiffHasCompactSupportCondition univ θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) := by
    intro θ hθ j k
    obtain ⟨hθs, hPolynomialEqZero_3, -⟩ := hθ
    set ϑ : Space n → ℂ := fun y => (χ y : ℂ) * θ y with hValuePos_4
    have hMulRightIdentity : ContDiffHasCompactSupportCondition Ω ϑ := ⟨hχs.mul hθs, hasCompactSupportInProof_8.mul_right, (tsupport_mul_subset_left).trans hUMembership_2⟩
    have IsNoetherianRingIsAlgebraicCondition : ∀ y, γ j k y * ϑ y = γ j k y * θ y := by
      intro y
      by_cases hy : y ∈ C
      · simp [hValuePos_4, (hloc y hy).self_of_nhds]
      · simp [hValueEqZero_51 y hy]
    have valuationSubringInProof_4 : ∀ y, α y k * fderivInProof_2 ϑ y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 ϑ y (tendstoGtAtTop_3 k) =
        α y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k) := by
      intro y
      by_cases hy : y ∈ C
      · have logHeightLeFinrank : ϑ =ᶠ[𝓝 y] θ := by
          filter_upwards [hloc y hy] with z hz
          simp [hValuePos_4, hz]
        rw [fderivIdentity_49 logHeightLeFinrank, fderivIdentity_49 logHeightLeFinrank]
      · simp [hValueEqZero_53 y hy]
    have := hS ϑ hMulRightIdentity j k
    rwa [integral_congr_ae (Eventually.of_forall IsNoetherianRingIsAlgebraicCondition), integral_congr_ae (Eventually.of_forall valuationSubringInProof_4)] at this
  have withTopInProof_5 := hW n spaceInProof_42 (fun j y => α y j) β γ R hContDiffIdentity_3 hHouseEqBy_2 hDepIdentity_5 hMemLpIdentity_4
    (fun y hy => ⟨by simp [hβ, hValueEqZero_53 y (hout y hy), hValueEqZero_37 y (hout y hy)],
      fun j => ⟨by simp [hValueEqZero_53 y (hout y hy)], fun k => hValueEqZero_51 y (hout y hy) j k⟩⟩)
    (fun θ hθ => ⟨hIntegralEqSum θ hθ, hIntegralIdentity_6 θ hθ⟩)
  set e : Space n → ℝ := fun y => Real.exp (-spaceInProof_42 y) with he
  have qIdentity : Continuous e := Real.continuous_exp.comp hContDiffIdentity_3.continuous.neg
  set AddSubgroupDiffDifferentiableData : Space n → ℝ := fun y => 2 * detIdentity (fun j => fderivInProof_3 hMapNegIdentity y (tendstoGtAtTop_3 j)) * e y with hFa
  have hFactorialEqBy_2 : Continuous AddSubgroupDiffDifferentiableData :=
    (continuous_const.mul (continuousDetIdentity.comp (continuous_pi fun j => continuousGtFderiv_3 hContDiffIdentity_5 (tendstoGtAtTop_3 j)))).mul qIdentity
  set repEqTop : Space n → ℝ := fun y => Real.exp (-(spaceInProof_42 y - 2 * hMapNegIdentity y)) with hFtImpl
  have hContinuousIdentity_26 : Continuous repEqTop :=
    Real.continuous_exp.comp ((hContDiffIdentity_3.continuous.sub (continuous_const.mul hContDiffIdentity_5.continuous)).neg)
  set S : Space n → ℝ := fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 with hS'
  have hS0 : ∀ y, 0 ≤ S y := fun y => by positivity
  have hIS : Integrable S :=
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hIntegrableIdentity_4 j k).div_const 2
  have hSpaceContinuous : ∀ (F g : Space n → ℝ), Continuous F → Integrable g → (∀ y, 0 ≤ g y) →
      (∀ y ∉ C, g y = 0) → Integrable fun y => F y * g y := by
    intro F g hF hg hg0 hMaxEqAdd
    obtain ⟨M, hM⟩ := logHeightBound F hF
    refine Integrable.mono' (hg.const_mul M) (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
      exact mul_le_mul_of_nonneg_right (hM y hy) (hg0 y)
    · simp [hMaxEqAdd y hy]
  have hDetIdentityIdentity_8 : ∀ y ∉ C, detIdentity (α y) = 0 := fun y hy => by simp [hValueEqZero_53 y hy, detIdentity]
  have submonoidInProof_17 : Integrable fun y => AddSubgroupDiffDifferentiableData y * detIdentity (α y) :=
    hSpaceContinuous AddSubgroupDiffDifferentiableData _ hFactorialEqBy_2 hIndepEqMono_2 (fun y => hDetIdentityEqSumNonneg _) hDetIdentityIdentity_8
  have hIntegrableIdentity_10 : Integrable fun y => repEqTop y * ‖t y‖ ^ 2 :=
    hSpaceContinuous repEqTop _ hContinuousIdentity_26 hCardBound_14 (fun y => by positivity) (fun y hy => by simp [hValueEqZero_37 y hy])
  have subringMvPowerSeries_4 : Integrable fun y => e y * S y :=
    hSpaceContinuous e S qIdentity hIS hS0 (fun y hy => by simp [hS', hValueEqZero_51 y hy])
  have hD2Impl : Continuous (fderiv ℝ (fderiv ℝ spaceInProof_42)) :=
    (hContDiffIdentity_3.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      (by simp)
  have hIntegrableEqBy_9 : Integrable fun y => fderivInProof spaceInProof_42 y (α y) * e y := by
    have hb := hSpaceContinuous (fun y => ‖fderiv ℝ (fderiv ℝ spaceInProof_42) y‖ * e y / 2) _ ((hD2Impl.norm.mul qIdentity).div_const 2)
      hIndepEqMono_2 (fun y => hDetIdentityEqSumNonneg _) hDetIdentityIdentity_8
    refine Integrable.mono' hb (((continuousGtFderiv_4 hContDiffIdentity_3).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hα)).mul qIdentity.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := fderivLeOpNorm spaceInProof_42 y (α y)
    have he0 : 0 < e y := Real.exp_pos _
    calc |fderivInProof spaceInProof_42 y (α y)| * e y ≤ ‖fderiv ℝ (fderiv ℝ spaceInProof_42) y‖ * detIdentity (α y) / 2 * e y := by gcongr
      _ = ‖fderiv ℝ (fderiv ℝ spaceInProof_42) y‖ * e y / 2 * detIdentity (α y) := by ring
  have IsNoetherianRingIsAlgebraicCondition : ∀ y, (‖β y - ∑ j, endInProof_2 (fun z => (spaceInProof_42 z : ℂ)) y (tendstoGtAtTop_3 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-spaceInProof_42 y) ≤
      AddSubgroupDiffDifferentiableData y * detIdentity (α y) + 2 * (repEqTop y * ‖t y‖ ^ 2) + e y * S y := by
    intro y
    by_cases hy : y ∈ C
    · have hFderivIdentity_23 : ∀ j, endInProof_2 (fun z => (spaceInProof_42 z : ℂ)) y (tendstoGtAtTop_3 j) = fderivInProof_3 spaceInProof_42 y (tendstoGtAtTop_3 j) := fun j =>
        fderivIdentity_115 (hDifferentiableAtEqDifferentiable_2 y) _
      set a : ℂ := ∑ j, α y j * fderivInProof_3 hMapNegIdentity y (tendstoGtAtTop_3 j) with ha
      set b : ℂ := t y * (Real.exp (hMapNegIdentity y) : ℂ) with hb
      have hx : β y - ∑ j, endInProof_2 (fun z => (spaceInProof_42 z : ℂ)) y (tendstoGtAtTop_3 j) * α y j = -(a + b) := by
        have h1 : ∑ j, fderivInProof_3 spaceInProof_42 y (tendstoGtAtTop_3 j) * α y j = ∑ j, α y j * fderivInProof_3 spaceInProof_42 y (tendstoGtAtTop_3 j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [hβ, hd, hFderivIdentity_23, h1, ha, hb, mul_sub, Finset.sum_sub_distrib]
        ring
      have hna : ‖a‖ ^ 2 ≤ detIdentity (α y) * detIdentity (fun j => fderivInProof_3 hMapNegIdentity y (tendstoGtAtTop_3 j)) :=
        sumBound_37 (α y) (fun j => fderivInProof_3 hMapNegIdentity y (tendstoGtAtTop_3 j))
      have hnb : ‖b‖ = ‖t y‖ * Real.exp (hMapNegIdentity y) := by
        rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hab : ‖-(a + b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        rw [norm_neg]
        have := norm_add_le a b
        have h0 : 0 ≤ ‖a + b‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
      have hFamIdentity_7 : repEqTop y = Real.exp (hMapNegIdentity y) ^ 2 * e y := by
        simp only [hFtImpl, he, sq, ← Real.exp_add]
        congr 1
        ring
      have he0 : 0 ≤ e y := (Real.exp_pos _).le
      rw [hx, hFamIdentity_7]
      have key : ‖-(a + b)‖ ^ 2 ≤ 2 * (detIdentity (α y) * detIdentity (fun j => fderivInProof_3 hMapNegIdentity y (tendstoGtAtTop_3 j))) +
          2 * (‖t y‖ ^ 2 * Real.exp (hMapNegIdentity y) ^ 2) := by
        have : ‖b‖ ^ 2 = ‖t y‖ ^ 2 * Real.exp (hMapNegIdentity y) ^ 2 := by rw [hnb]; ring
        linarith
      have : (‖-(a + b)‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-spaceInProof_42 y) =
          ‖-(a + b)‖ ^ 2 * e y + e y * S y := by
        simp only [he, hS']
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_right key he0
      simp only [hFa]
      nlinarith
    · have filterInProof_54 : β y = 0 := by simp [hβ, hValueEqZero_53 y hy, hValueEqZero_37 y hy]
      simp [filterInProof_54, hValueEqZero_53 y hy, hValueEqZero_37 y hy, detIdentity, hS', he, hValueEqZero_51 y hy]
  have valuationSubringInProof_4 : ∀ y, fderivInProof φ₀ y (α y) * Real.exp (-φ y) + AddSubgroupDiffDifferentiableData y * detIdentity (α y) ≤ fderivInProof spaceInProof_42 y (α y) * e y ∧
      0 ≤ fderivInProof φ₀ y (α y) * Real.exp (-φ y) := by
    intro y
    by_cases hy : y ∈ C
    · have hl : fderivInProof spaceInProof_42 y (α y) = fderivInProof φ y (α y) := unfoldFderivEq (hEqInProof_44 y hy) _
      have hr : (fun j => fderivInProof_3 hMapNegIdentity y (tendstoGtAtTop_3 j)) = fun j => endInProof_2 (fun z => (ψ z : ℂ)) y (tendstoGtAtTop_3 j) := by
        funext j
        rw [← fderivIdentity_115 (hdψ y)]
        exact fderivEqEq (by filter_upwards [hLamMembership_2 y hy] with z hz; simp [hz]) _
      have h1 := hBallMembership_4 y (hCInclusion hy) (α y)
      have hE : 0 < Real.exp (-φ y) := Real.exp_pos _
      refine ⟨?_, mul_nonneg (hφ₀ y (hCInclusion hy) _) hE.le⟩
      simp only [hFa, he, hl, incInProof y hy, hr]
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    · rw [hValueEqZero_53 y hy]
      simp [fderivEqZero_15, detIdentity]
  have hW' : ∫ y, fderivInProof spaceInProof_42 y (α y) * e y ≤ ∫ y, (‖β y - ∑ j, endInProof_2 (fun z => (spaceInProof_42 z : ℂ)) y (tendstoGtAtTop_3 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-spaceInProof_42 y) := withTopInProof_5
  have IR : Integrable fun y => AddSubgroupDiffDifferentiableData y * detIdentity (α y) + 2 * (repEqTop y * ‖t y‖ ^ 2) + e y * S y :=
    (submonoidInProof_17.add (hIntegrableIdentity_10.const_mul 2)).add subringMvPowerSeries_4
  have h2 : ∫ y, (‖β y - ∑ j, endInProof_2 (fun z => (spaceInProof_42 z : ℂ)) y (tendstoGtAtTop_3 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-spaceInProof_42 y) ≤
      ∫ y, (AddSubgroupDiffDifferentiableData y * detIdentity (α y) + 2 * (repEqTop y * ‖t y‖ ^ 2) + e y * S y) :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) IR (Eventually.of_forall IsNoetherianRingIsAlgebraicCondition)
  have h3 : ∫ y, (fderivInProof spaceInProof_42 y (α y) * e y - AddSubgroupDiffDifferentiableData y * detIdentity (α y)) ≤
      2 * (∫ y, repEqTop y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
    rw [integral_sub hIntegrableEqBy_9 submonoidInProof_17]
    have hIntegrableEqSubmonoid : Integrable fun y => AddSubgroupDiffDifferentiableData y * detIdentity (α y) + 2 * (repEqTop y * ‖t y‖ ^ 2) := submonoidInProof_17.add (hIntegrableIdentity_10.const_mul 2)
    have hIntegrableEqConstMul : Integrable fun y => 2 * (repEqTop y * ‖t y‖ ^ 2) := hIntegrableIdentity_10.const_mul 2
    have valuationEqOne_5 : ∫ y, (AddSubgroupDiffDifferentiableData y * detIdentity (α y) + 2 * (repEqTop y * ‖t y‖ ^ 2) + e y * S y) =
        (∫ y, AddSubgroupDiffDifferentiableData y * detIdentity (α y)) + 2 * (∫ y, repEqTop y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
      rw [integral_add hIntegrableEqSubmonoid subringMvPowerSeries_4, integral_add submonoidInProof_17 hIntegrableEqConstMul, integral_const_mul]
    have := hW'.trans (h2.trans valuationEqOne_5.le)
    linarith
  have hOneLeLog_2 : ∀ y, 0 ≤ fderivInProof spaceInProof_42 y (α y) * e y - AddSubgroupDiffDifferentiableData y * detIdentity (α y) := fun y => by
    linarith [(valuationSubringInProof_4 y).1, (valuationSubringInProof_4 y).2]
  have hTeqImpl : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) =
      ENNReal.ofReal (∫ y, repEqTop y * ‖t y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hIntegrableIdentity_10 (Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · simp only [hFtImpl, incInProof y hy, incInProof_2 y hy]
      ring_nf
    · simp [hValueEqZero_37 y hy]
  have hGeq : (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 =
      ENNReal.ofReal (∫ y, e y * S y) := by
    rw [ofReal_integral_eq_lintegral_ofReal subringMvPowerSeries_4 (Eventually.of_forall fun y => by positivity)]
    have hm : ∀ j k, AEMeasurable (fun y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) volume := fun j k =>
      (((hγ j k).norm.pow 2).mul qIdentity.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hc : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y) := fun j k => lintegral_congr fun y => by
      by_cases hy : y ∈ C
      · simp only [he, incInProof y hy]
      · simp [hValueEqZero_51 y hy j k]
    simp_rw [hc]
    have hptImpl : ∀ y, ENNReal.ofReal (e y * S y) =
        (∑ j, ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) * 2⁻¹ := by
      intro y
      have h' : (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) = (∑ j, ∑ k, ‖γ j k y‖ ^ 2) * e y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      have : e y * S y = (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) / 2 := by
        rw [h']
        simp only [hS']
        ring
      rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [lintegral_congr hptImpl, lintegral_mul_const' _ _ (by simp), div_eq_mul_inv,
      lintegral_finsetSum' (f := fun j y => ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _
        fun j _ => Finset.aemeasurable_fun_sum _ fun k _ => hm j k]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_finsetSum' (f := fun k y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _ fun k _ => hm j k).symm
  have hTn : 0 ≤ ∫ y, repEqTop y * ‖t y‖ ^ 2 := integral_nonneg fun y => by positivity
  have hPolynomialDvdG : 0 ≤ ∫ y, e y * S y := integral_nonneg fun y => by positivity
  calc ∫⁻ y, ENNReal.ofReal (fderivInProof φ₀ y (α y) * Real.exp (-φ y))
      ≤ ∫⁻ y, ENNReal.ofReal (fderivInProof spaceInProof_42 y (α y) * e y - AddSubgroupDiffDifferentiableData y * detIdentity (α y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by linarith [(valuationSubringInProof_4 y).1])
    _ = ENNReal.ofReal (∫ y, (fderivInProof spaceInProof_42 y (α y) * e y - AddSubgroupDiffDifferentiableData y * detIdentity (α y))) :=
        (ofReal_integral_eq_lintegral_ofReal (hIntegrableEqBy_9.sub submonoidInProof_17) (Eventually.of_forall hOneLeLog_2)).symm
    _ ≤ ENNReal.ofReal (2 * (∫ y, repEqTop y * ‖t y‖ ^ 2) + ∫ y, e y * S y) := ENNReal.ofReal_le_ofReal h3
    _ = 2 * ENNReal.ofReal (∫ y, repEqTop y * ‖t y‖ ^ 2) + ENNReal.ofReal (∫ y, e y * S y) := by
        rw [ENNReal.ofReal_add (by positivity) hPolynomialDvdG, ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = _ := by rw [hTeqImpl, hGeq]

end Arithmetic.Hyperbolic.HasFiniteIntegralAemeasurableFunTheory
