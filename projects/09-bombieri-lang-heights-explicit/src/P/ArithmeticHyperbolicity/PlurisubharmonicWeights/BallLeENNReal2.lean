import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.ContinuousOfTsupportSubsetTsupportTheory

variable {n : ℕ}

private lemma valueEqZero_1354 {β : Type} [Zero β] [TopologicalSpace β] {f : Space n → β} {x : Space n}
    (hx : x ∉ tsupport f) : f x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

private lemma continuousGtMul_2 {U : Set (Space n)} {ψ φ : Space n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Continuous (fun x => ψ x * φ x) :=
  ContinuousOn.continuous_of_tsupport_subset (hψ.continuousOn.mul hφ) hU
    ((tsupport_mul_subset_left).trans hs)

private lemma hasCompactSupportInProof_4 {f g : Space n → ℝ} (hg : HasCompactSupport g)
    (h : Function.support f ⊆ tsupport g) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hg (isClosed_tsupport f) (closure_minimal h (isClosed_tsupport g))

private lemma integrableGtMul_4 {U : Set (Space n)} {ψ φ : Space n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (finsuppSingle_55 : HasCompactSupport ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * φ x) :=
  (continuousGtMul_2 hU hψ hφ hs).integrable_of_hasCompactSupport finsuppSingle_55.mul_right

private lemma fderivIdentity_69 {χ v : Space n → ℝ} {U : Set (Space n)} (hU : IsOpen U)
    (hχ : ContDiff ℝ 2 χ) (hasCompactSupportInProof_8 : HasCompactSupport χ) (hsU : tsupport χ ⊆ U)
    (hvImpl : ContDiffOn ℝ 2 v U) (u : Space n) :
    ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, fderiv ℝ (fderiv ℝ χ) x u u * v x := by
  have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hvImpl.fderiv_of_isOpen hU (by norm_num)
  have hv2Impl : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
  have hRangeNotMem : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (hvImpl.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have hHasFDerivAtIdentity_4 : ∀ x ∈ U, HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x := fun x hx =>
    ((hv1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set g₁ : Space n → ℝ := fun x => fderiv ℝ v x u with hg₁
  have hHasFDerivAt_4 : ∀ x ∈ U, HasFDerivAt g₁
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ v) x)) x := fun x hx =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (hHasFDerivAtIdentity_4 x hx)
  have hFderivIdentity_6 : ∀ x ∈ U, fderiv ℝ g₁ x u = fderiv ℝ (fderiv ℝ v) x u u := fun x hx => by
    rw [(hHasFDerivAt_4 x hx).fderiv]; rfl
  have hContinuousOnIdentity_18 : ContinuousOn g₁ U :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hv1.continuousOn)
  have hContinuousOnEqBy_10 : ContinuousOn (fun x => fderiv ℝ g₁ x u) U := by
    have : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ v) x u u) U :=
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) u).continuous).comp_continuousOn hv2Impl
    exact this.congr fun x hx => hFderivIdentity_6 x hx
  have hOneIdentity_22 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hHasFDerivAtEqDifferentiableAt : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ.differentiable (by norm_num)) x
  set f₂ : Space n → ℝ := fun x => fderiv ℝ χ x u with hf₂
  have hHasFDerivAt_3 : ∀ x, HasFDerivAt f₂
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ χ) x)) x := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((hOneIdentity_22.differentiable (by norm_num)) x).hasFDerivAt
  have hf₂' : ∀ x, fderiv ℝ f₂ x u = fderiv ℝ (fderiv ℝ χ) x u u := fun x => by
    rw [(hHasFDerivAt_3 x).fderiv]; rfl
  have hContinuousIdentity_22 : Continuous f₂ :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp hOneIdentity_22.continuous
  have hContinuousIdentity_20 : Continuous (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) u).continuous).comp
      ((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hSupportEqBy_38 : Function.support f₂ ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ χ x = 0 := valueEqZero_1354 (fun h' => h (tsupport_fderiv_subset ℝ h'))
    simp [hf₂, this]
  have hTsupportEqClosureMinimal_2 : tsupport f₂ ⊆ tsupport χ := closure_minimal hSupportEqBy_38 (isClosed_tsupport χ)
  have hHasCompactSupportIdentity_3 : HasCompactSupport f₂ := hasCompactSupportInProof_4 hasCompactSupportInProof_8 hSupportEqBy_38
  have hSupportEqBy_21 : Function.support (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := valueEqZero_1354
      (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    simp [this]
  have hHasCompactSupportIdentity_2 : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    hasCompactSupportInProof_4 hasCompactSupportInProof_8 hSupportEqBy_21
  have hTsupportIdentity_3 : tsupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ :=
    closure_minimal hSupportEqBy_21 (isClosed_tsupport χ)
  have hvc : ContinuousOn v U := hvImpl.continuousOn
  have hContinuousOnIdentity_24 : ContinuousOn (fun x => fderiv ℝ v x u) U := hContinuousOnIdentity_18
  have step1Impl : ∫ x, χ x * fderiv ℝ g₁ x u = -∫ x, fderiv ℝ χ x u * g₁ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrableGtMul_4 hU hContinuousIdentity_22 hHasCompactSupportIdentity_3 hContinuousOnIdentity_18 (hTsupportEqClosureMinimal_2.trans hsU))
      (integrableGtMul_4 hU hχ.continuous hasCompactSupportInProof_8 hContinuousOnEqBy_10 hsU)
      (integrableGtMul_4 hU hχ.continuous hasCompactSupportInProof_8 hContinuousOnIdentity_18 hsU)
      (fun x _ => hHasFDerivAtEqDifferentiableAt x)
      (fun x hx => (hHasFDerivAt_4 x (hsU hx)).differentiableAt)
  have step2Impl : ∫ x, f₂ x * fderiv ℝ v x u = -∫ x, fderiv ℝ f₂ x u * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by
        have := integrableGtMul_4 hU hContinuousIdentity_20 hHasCompactSupportIdentity_2 hvc (hTsupportIdentity_3.trans hsU)
        exact this.congr (Eventually.of_forall fun x => by simp only [hf₂' x]))
      (integrableGtMul_4 hU hContinuousIdentity_22 hHasCompactSupportIdentity_3 hContinuousOnIdentity_24 (hTsupportEqClosureMinimal_2.trans hsU))
      (integrableGtMul_4 hU hContinuousIdentity_22 hHasCompactSupportIdentity_3 hvc (hTsupportEqClosureMinimal_2.trans hsU))
      (fun x _ => (hHasFDerivAt_3 x).differentiableAt)
      (fun x hx => hRangeNotMem x (hsU (hTsupportEqClosureMinimal_2 hx)))
  have lhs : ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, χ x * fderiv ℝ g₁ x u := by
    congr 1; funext x
    by_cases hx : x ∈ U
    · rw [hFderivIdentity_6 x hx]
    · have : χ x = 0 := valueEqZero_1354 (fun h => hx (hsU h))
      simp [this]
  rw [lhs, step1Impl]
  change -∫ x, f₂ x * fderiv ℝ v x u = _
  rw [step2Impl, neg_neg]
  congr 1; funext x; rw [hf₂' x]

theorem ballLeENNReal_3 {n : ℕ} (y₀ : Space n) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (b : ℝ) (v : Space n → ℝ), (∀ y ∈ ball y₀ r₂, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball y₀ r₂, |v y| ≤ b) → (∀ y ∈ ball y₀ r₂, 0 ≤ fderivInProof_6 v y) →
        ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (fderivInProof_6 v y) ≤ ENNReal.ofReal b * C := by
  let χ : ContDiffBump y₀ := ⟨r₁, (r₁ + r₂) / 2, h₁, by linarith⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have hasCompactSupportInProof_8 : HasCompactSupport χ := χ.hasCompactSupport
  set U : Set (Space n) := ball y₀ r₂ with hUdef
  have hU : IsOpen U := isOpen_ball
  have hsU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by simp [χ]; linarith)
  set Q : (Space n → ℝ) → Space n → Space n → ℝ := fun f x u => fderiv ℝ (fderiv ℝ f) x u u with hQ
  have htrImpl : ∀ (f : Space n → ℝ) x, fderivInProof_6 f x = ∑ j, (Q f x (tendstoGtAtTop_3 j) + Q f x (I • tendstoGtAtTop_3 j)) / 4 := by
    intro f x; rfl
  set T : Space n → ℝ := fderivInProof_6 χ with hT
  have hContDiffAtIdentity_7 : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hContinuousIdentity_14 : ∀ u, Continuous (fun x => Q χ x u) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) u).continuous).comp hContDiffAtIdentity_7
  have isPreconnectedInProof_12 : Continuous T := by
    have : T = fun x => ∑ j, (Q χ x (tendstoGtAtTop_3 j) + Q χ x (I • tendstoGtAtTop_3 j)) / 4 := funext fun x => htrImpl χ x
    rw [this]
    exact continuous_finsetSum _ fun j _ => ((hContinuousIdentity_14 _).add (hContinuousIdentity_14 _)).div_const _
  have hT0Impl : ∀ x, x ∉ tsupport χ → T x = 0 := by
    intro x hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := valueEqZero_1354
      (fun h' => hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    rw [hT, htrImpl]; simp [hQ, this]
  have hTs : Function.support T ⊆ tsupport χ := fun x hx => by
    by_contra h; exact hx (hT0Impl x h)
  have hHasCompactSupportIdentity : HasCompactSupport T := hasCompactSupportInProof_4 hasCompactSupportInProof_8 hTs
  have hTsupportEqClosureMinimal : tsupport T ⊆ U := (closure_minimal hTs (isClosed_tsupport χ)).trans hsU
  refine ⟨ENNReal.ofReal (∫ x, |T x|), ENNReal.ofReal_ne_top, ?_⟩
  intro b v hvImpl hb hnn
  have hb0Impl : 0 ≤ b := (abs_nonneg _).trans (hb y₀ (mem_ball_self (h₁.trans h₁₂)))
  have hvU : ContDiffOn ℝ 2 v U := fun x hx => (hvImpl x hx).contDiffWithinAt
  have hvc : ContinuousOn v U := hvU.continuousOn
  have comapAlgebraMap_11 : ∀ u, ContinuousOn (fun x => Q v x u) U := fun u => by
    have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hvU.fderiv_of_isOpen hU (by norm_num)
    have hv2Impl : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
      (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) u).continuous).comp_continuousOn hv2Impl
  have hIntegrableIdentity_2 : ∀ u, Integrable (fun x => χ x * Q v x u) := fun u =>
    integrableGtMul_4 hU hχ.continuous hasCompactSupportInProof_8 (comapAlgebraMap_11 u) hsU
  have hContinuousIdentity_2 : ∀ u, Integrable (fun x => Q χ x u * v x) := fun u => by
    have hsuImpl : Function.support (fun x => Q χ x u) ⊆ tsupport χ := by
      intro x hx
      by_contra h
      apply hx
      have : fderiv ℝ (fderiv ℝ χ) x = 0 := valueEqZero_1354
        (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
      simp [hQ, this]
    exact integrableGtMul_4 hU (hContinuousIdentity_14 u) (hasCompactSupportInProof_4 hasCompactSupportInProof_8 hsuImpl) hvc
      ((closure_minimal hsuImpl (isClosed_tsupport χ)).trans hsU)
  have hConjIdentity_2 : ∀ u, ∫ x, χ x * Q v x u = ∫ x, Q χ x u * v x := fun u =>
    fderivIdentity_69 hU hχ hasCompactSupportInProof_8 hsU hvU u
  have hFderivIdentity_10 : (fun x => χ x * fderivInProof_6 v x) =
      fun x => ∑ j, (χ x * Q v x (tendstoGtAtTop_3 j) + χ x * Q v x (I • tendstoGtAtTop_3 j)) / 4 := by
    funext x; rw [htrImpl, Finset.mul_sum]; congr 1; funext j; ring
  have hMulLeMulOfNonnegRightIdentity_9 : (fun x => T x * v x) =
      fun x => ∑ j, (Q χ x (tendstoGtAtTop_3 j) * v x + Q χ x (I • tendstoGtAtTop_3 j) * v x) / 4 := by
    funext x; rw [hT, htrImpl, Finset.sum_mul]; congr 1; funext j; ring
  have hint : Integrable (fun x => χ x * fderivInProof_6 v x) := by
    rw [hFderivIdentity_10]
    exact integrable_finsetSum _ fun j _ => ((hIntegrableIdentity_2 _).add (hIntegrableIdentity_2 _)).div_const _
  have hIntegrableEqBy_8 : Integrable (fun x => T x * v x) := by
    rw [hMulLeMulOfNonnegRightIdentity_9]
    exact integrable_finsetSum _ fun j _ => ((hContinuousIdentity_2 _).add (hContinuousIdentity_2 _)).div_const _
  have heq : ∫ x, χ x * fderivInProof_6 v x = ∫ x, T x * v x := by
    have i1Impl : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (χ x * Q v x (tendstoGtAtTop_3 j) + χ x * Q v x (I • tendstoGtAtTop_3 j)) / 4) :=
      fun j _ => ((hIntegrableIdentity_2 _).add (hIntegrableIdentity_2 _)).div_const _
    have i2Impl : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (Q χ x (tendstoGtAtTop_3 j) * v x + Q χ x (I • tendstoGtAtTop_3 j) * v x) / 4) :=
      fun j _ => ((hContinuousIdentity_2 _).add (hContinuousIdentity_2 _)).div_const _
    rw [hFderivIdentity_10, hMulLeMulOfNonnegRightIdentity_9, integral_finsetSum _ i1Impl, integral_finsetSum _ i2Impl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_div, integral_add (hIntegrableIdentity_2 _) (hIntegrableIdentity_2 _),
      integral_add (hContinuousIdentity_2 _) (hContinuousIdentity_2 _), hConjIdentity_2, hConjIdentity_2]
  have hnn' : ∀ x, 0 ≤ χ x * fderivInProof_6 v x := by
    intro x
    by_cases hx : x ∈ U
    · exact mul_nonneg (χ.nonneg' x) (hnn x hx)
    · have : χ x = 0 := valueEqZero_1354 (fun h => hx (hsU h))
      simp [this]
  have hbound : ∫ x, T x * v x ≤ ∫ x, |T x| * b := by
    refine integral_mono hIntegrableEqBy_8 ((isPreconnectedInProof_12.abs.integrable_of_hasCompactSupport hHasCompactSupportIdentity.abs).mul_const b) ?_
    intro x
    by_cases hx : x ∈ U
    · calc T x * v x ≤ |T x * v x| := le_abs_self _
        _ = |T x| * |v x| := abs_mul _ _
        _ ≤ |T x| * b := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
    · have : T x = 0 := hT0Impl x (fun h => hx (hsU h))
      simp [this]
  calc ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (fderivInProof_6 v y)
      = ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (χ y * fderivInProof_6 v y) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y * fderivInProof_6 v y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, χ y * fderivInProof_6 v y) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn')).symm
    _ ≤ ENNReal.ofReal (∫ x, |T x| * b) := by rw [heq]; exact ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal b * ENNReal.ofReal (∫ x, |T x|) := by
        rw [integral_mul_const, mul_comm, ENNReal.ofReal_mul hb0Impl]

end Arithmetic.Hyperbolic.ContinuousOfTsupportSubsetTsupportTheory
