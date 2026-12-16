import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.DifferentiableOneSupportFderivTheory
open Arithmetic.Hyperbolic
variable {n : ℕ}

private def mapOfAppendLengthEqZero : Space (n + 1) →L[ℂ] Space n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private lemma mapOfAppendLengthEqZeroEqTail_2 : ⇑(mapOfAppendLengthEqZero : Space (n + 1) →L[ℂ] Space n) = Fin.tail := rfl

private lemma mapOfAppendLengthEqZeroEqTail :
    ⇑((mapOfAppendLengthEqZero : Space (n + 1) →L[ℂ] Space n).restrictScalars ℝ) = Fin.tail := rfl

private lemma contDiffGt {m : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (detIdentity : Space m → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma addIdentity_347 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v w : E) :
    fderivInProof_2 g y (v + w) = fderivInProof_2 g y v + fderivInProof_2 g y w := by
  simp only [fderivInProof_2, smul_add, map_add]; ring

private lemma starRingEndIdentity_8 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v : E) (c : ℂ) :
    fderivInProof_2 g y (c • v) = (starRingEnd ℂ) c * fderivInProof_2 g y v := by
  have h1 : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : I • c • v = (-c.im) • v + c.re • (I • v) := by
    rw [← mul_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    have : I * (↑c.re + ↑c.im * I) = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hc : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  set D := fderiv ℝ g y
  have e1 : D (c • v) = c.re • D v + c.im • D (I • v) := by
    rw [h1, D.map_add, D.map_smul, D.map_smul]
  have e2 : D (I • c • v) = (-c.im) • D v + c.re • D (I • v) := by
    rw [h2, D.map_add, D.map_smul, D.map_smul]
  simp only [fderivInProof_2]
  rw [e1, e2, hc]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (↑c.im * D (I • v) / 2) * Complex.I_sq

private lemma fderivEqZero_12 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y : E) :
    fderivInProof_2 g y 0 = 0 := by
  simp [fderivInProof_2]

private lemma starRingEndIdentity_5 {m : ℕ} (g : Space m → ℂ) (y v : Space m) :
    fderivInProof_2 g y v = ∑ j, (starRingEnd ℂ) (v j) * fderivInProof_2 g y (tendstoGtAtTop_3 j) := by
  have hvImpl : v = ∑ j, v j • tendstoGtAtTop_3 j := by
    ext i; simp [tendstoGtAtTop_3, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvImpl]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [fderivEqZero_12]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_347, starRingEndIdentity_8, ih]

private lemma sumBound_37 {m : ℕ} (a b : Fin m → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma normLeDetIdentity_4 {m : ℕ} (g : Space m → ℂ) (y v : Space m) :
    ‖fderivInProof_2 g y v‖ ^ 2 ≤ (detIdentity fun j => fderivInProof_2 g y (tendstoGtAtTop_3 j)) * detIdentity v := by
  rw [starRingEndIdentity_5]
  refine (sumBound_37 _ _).trans (le_of_eq ?_)
  simp only [detIdentity, Complex.norm_conj]; ring


private lemma hasDerivAtGtLog_2 (l : ℝ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => l * Real.log (1 + y)) (l * (1 / (1 + x))) x :=
  (((hasDerivAt_id' x).const_add 1).log hx.ne').const_mul l

private lemma derivIdentity_19 (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y => l * Real.log (1 + y)) x = l * (1 / (1 + x)) ∧
      deriv (deriv fun y => l * Real.log (1 + y)) x = l * (-1 / (1 + x) ^ 2) := by
  refine ⟨(hasDerivAtGtLog_2 l (by linarith)).deriv, ?_⟩
  have he : (deriv fun y => l * Real.log (1 + y)) =ᶠ[𝓝 x] fun y => l * (1 + y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < x by linarith)] with y hy
    rw [(hasDerivAtGtLog_2 l (by linarith [mem_Ioi.mp hy])).deriv, one_div]
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id' x).const_add 1).inv (by linarith : (1 : ℝ) + x ≠ 0)).const_mul l
  exact h.deriv

private lemma detIdentityLeLog (hL : SpaceContDiffAtCondition) {l : ℝ} (hl : 0 < l) (q v : Space (n + 1)) :
    l * detIdentity (Fin.tail v) / (1 + detIdentity (Fin.tail q)) ^ 2 ≤
      fderivInProof (fun q => l * Real.log (1 + detIdentity (Fin.tail q))) q v := by
  obtain ⟨-, h2, h3, h4⟩ := hL
  have hN : 0 ≤ detIdentity (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
  have hV : 0 ≤ detIdentity (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
  have hContDiffIdentity : ContDiff ℝ 2 (fun q : Space (n + 1) => detIdentity (Fin.tail q)) :=
    contDiffGt.comp (mapOfAppendLengthEqZero.restrictScalars ℝ).contDiff
  have hBallMembership_4 : fderivInProof (fun q : Space (n + 1) => detIdentity (Fin.tail q)) q v = detIdentity (Fin.tail v) := by
    have han : AnalyticAt ℂ (Fin.tail : Space (n + 1) → Space n) q := by
      rw [← mapOfAppendLengthEqZeroEqTail_2]; exact mapOfAppendLengthEqZero.analyticAt q
    have := h2 (Space (n + 1)) (Space n) detIdentity Fin.tail q v contDiffGt.contDiffAt han
    rw [show (fun q : Space (n + 1) => detIdentity (Fin.tail q)) = detIdentity ∘ Fin.tail from rfl, this]
    rw [show fderiv ℂ (Fin.tail : Space (n + 1) → Space n) q = mapOfAppendLengthEqZero by
      rw [← mapOfAppendLengthEqZeroEqTail_2]; exact mapOfAppendLengthEqZero.fderiv]
    exact (h4 n _ _).1
  have hdel : endInProof_2 (fun z : Space (n + 1) => ((detIdentity (Fin.tail z) : ℝ) : ℂ)) q v = star (Fin.tail q) ⬝ᵥ Fin.tail v := by
    have hG : DifferentiableAt ℝ (fun z : Space n => (detIdentity z : ℂ)) (Fin.tail q) :=
      Complex.ofRealCLM.differentiableAt.comp _ (contDiffGt (k := 1)).differentiable_one.differentiableAt
    have hfd := fderiv_comp q hG ((mapOfAppendLengthEqZero.restrictScalars ℝ).differentiableAt)
    rw [show fderiv ℝ (Fin.tail : Space (n + 1) → Space n) q = mapOfAppendLengthEqZero.restrictScalars ℝ by
      rw [← mapOfAppendLengthEqZeroEqTail]; exact (mapOfAppendLengthEqZero.restrictScalars ℝ).fderiv] at hfd
    have := (h4 n (Fin.tail q) (Fin.tail v)).2
    simp only [endInProof_2] at this ⊢
    erw [hfd]
    exact this
  have hContDiffAtIdentity_7 : ContDiffAt ℝ 2 (fun x => l * Real.log (1 + x)) (detIdentity (Fin.tail q)) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by positivity))
  have hχ := h3 (Space (n + 1)) (fun x => l * Real.log (1 + x)) (fun q => detIdentity (Fin.tail q)) q v
    hContDiffIdentity.contDiffAt hContDiffAtIdentity_7
  obtain ⟨hd1Impl, hd2Impl⟩ := derivIdentity_19 l hN
  rw [show (fun q : Space (n + 1) => l * Real.log (1 + detIdentity (Fin.tail q))) =
    (fun x => l * Real.log (1 + x)) ∘ (fun q => detIdentity (Fin.tail q)) from rfl, hχ, hBallMembership_4, hdel, hd1Impl, hd2Impl]
  have hP : ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2 ≤ detIdentity (Fin.tail q) * detIdentity (Fin.tail v) := by
    have := sumBound_37 (fun i => star (Fin.tail q i)) (Fin.tail v)
    simpa [dotProduct, detIdentity, norm_star] using this
  set N := detIdentity (Fin.tail q)
  set V := detIdentity (Fin.tail v)
  set P := ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2
  have key : l * (1 / (1 + N)) * V + l * (-1 / (1 + N) ^ 2) * P - l * V / (1 + N) ^ 2 =
      l * (N * V - P) / (1 + N) ^ 2 := by
    field_simp; ring
  have : 0 ≤ l * (N * V - P) / (1 + N) ^ 2 :=
    div_nonneg (mul_nonneg hl.le (sub_nonneg.2 hP)) (by positivity)
  linarith

private lemma continuousTail : Continuous (Fin.tail : Space (n + 1) → Space n) := by
  rw [← mapOfAppendLengthEqZeroEqTail_2]; exact mapOfAppendLengthEqZero.continuous

private lemma tailIdentity_6 {g : Space n → ℂ} {q : Space (n + 1)} (hg : DifferentiableAt ℝ g (Fin.tail q))
    (v : Space (n + 1)) : fderivInProof_2 (fun q => g (Fin.tail q)) q v = fderivInProof_2 g (Fin.tail q) (Fin.tail v) := by
  have hfd := fderiv_comp q hg ((mapOfAppendLengthEqZero.restrictScalars ℝ).differentiableAt)
  rw [show fderiv ℝ (Fin.tail : Space (n + 1) → Space n) q = mapOfAppendLengthEqZero.restrictScalars ℝ by
    rw [← mapOfAppendLengthEqZeroEqTail]; exact (mapOfAppendLengthEqZero.restrictScalars ℝ).fderiv] at hfd
  simp only [fderivInProof_2]
  erw [hfd]
  rfl

theorem spaceGtLog (hL : SpaceContDiffAtCondition) {Ω : Set (Space (n + 1))} (mvPowerSeriesPderiv : IsOpen Ω) {root : Space (n + 1) → ℂ}
    (oneLeExpExp : ContinuousOn root Ω) {U : Set (Space n)} (hUo : IsOpen U) {t : Space n → ℂ} (ht : ContinuousOn t U)
    (heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q'))
    {y₀ : Space n} {r : ℝ} (hU : closedBall y₀ r ⊆ U) {g : Space n → ℂ} (hg : ContDiffHasCompactSupportCondition (ball y₀ r) g) {l : ℝ}
    (hl : 0 < l) :
    ContDiffOnContinuousOnCondition Ω ({q : Space (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q => g (Fin.tail q))
      ({q : Space (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q =>
        (1 + detIdentity (Fin.tail q)) ^ 2 / l * detIdentity fun j => fderivInProof_2 g (Fin.tail q) (tendstoGtAtTop_3 j))
      fun q => l * Real.log (1 + detIdentity (Fin.tail q)) := by
  have hgcImpl : ContDiff ℝ ∞ g := hg.1
  have htsImpl : tsupport g ⊆ closedBall y₀ r := hg.2.2.trans ball_subset_closedBall
  have hg0 : ∀ ξ, ξ ∉ closedBall y₀ r → g ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h => hξ (htsImpl h)
  have hClosedBall_2 : ∀ ξ, ξ ∉ closedBall y₀ r → ∀ v, fderivInProof_2 g ξ v = 0 := by
    intro ξ hξ v
    have : fderiv ℝ g ξ = 0 := by
      by_contra h
      exact hξ (htsImpl (support_fderiv_subset ℝ h))
    simp [fderivInProof_2, this]
  set S : Set (Space (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with hSdef
  set k : Space n → ℝ := fun ξ => (1 + detIdentity ξ) ^ 2 / l * detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j) with hk
  have hk0Impl : ∀ ξ, ξ ∉ closedBall y₀ r → k ξ = 0 := by
    intro ξ hξ; simp [hk, hClosedBall_2 ξ hξ, detIdentity]
  have hContinuousIdentity_4 : ∀ m : ℕ, Continuous (detIdentity : Space m → ℝ) := fun m => (contDiffGt (k := 0)).continuous
  have realInProof_40 : Continuous k := by
    have hD : ∀ j, Continuous fun ξ => fderivInProof_2 g ξ (tendstoGtAtTop_3 j) := by
      intro j
      have hfc := hgcImpl.continuous_fderiv (by simp)
      simp only [fderivInProof_2]
      fun_prop
    have hN : Continuous fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j) := by
      simp only [detIdentity]; fun_prop
    simp only [hk]
    exact (((continuous_const.add (hContinuousIdentity_4 n)).pow 2).div_const l).mul hN
  have hloc : ∀ q ∈ Ω,
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] (fun q => g (Fin.tail q)) ∧
        (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] (fun q => k (Fin.tail q))) ∨
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] 0 ∧ (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] 0) := by
    intro q hq
    by_cases hqS : q ∈ S
    · left
      have logHeightLeFinrank : ∀ᶠ q' in 𝓝 q, q' ∈ S := by
        filter_upwards [heq q hq hqS.1 hqS.2,
          continuousTail.continuousAt.preimage_mem_nhds (hUo.mem_nhds hqS.1)] with q' h1 h2
        exact ⟨h2, h1⟩
      constructor <;> filter_upwards [logHeightLeFinrank] with q' hq' <;> simp [Set.indicator_of_mem hq']
    · right
      by_cases hLogLeU : Fin.tail q ∈ U
      · have hNeInProof : root q ≠ t (Fin.tail q) := fun h => hqS ⟨hLogLeU, h⟩
        have hc : ContinuousAt (fun q' => root q' - t (Fin.tail q')) q :=
          (oneLeExpExp.continuousAt (mvPowerSeriesPderiv.mem_nhds hq)).sub
            ((ht.continuousAt (hUo.mem_nhds hLogLeU)).comp continuousTail.continuousAt)
        have logHeightLeFinrank : ∀ᶠ q' in 𝓝 q, q' ∉ S := by
          filter_upwards [hc.eventually_ne (sub_ne_zero.2 hNeInProof)] with q' h hS'
          exact h (sub_eq_zero.2 hS'.2)
        constructor <;> filter_upwards [logHeightLeFinrank] with q' hq' <;> simp [Set.indicator_of_notMem hq']
      · have coeffInProof_55 : Fin.tail q ∉ closedBall y₀ r := fun h => hLogLeU (hU h)
        have logHeightLeFinrank : ∀ᶠ q' in 𝓝 q, (Fin.tail q' : Space n) ∉ closedBall y₀ r :=
          continuousTail.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds coeffInProof_55)
        constructor <;> filter_upwards [logHeightLeFinrank] with q' hq' <;>
          by_cases h : q' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, hg0 _ hq', hk0Impl _ hq']
  have hgt : ContDiff ℝ ∞ fun q : Space (n + 1) => g (Fin.tail q) :=
    hgcImpl.comp (mapOfAppendLengthEqZero.restrictScalars ℝ).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hloc q hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (hgt.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
    · exact (contDiff_const.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
  · refine ContDiff.contDiffOn ?_
    refine contDiff_const.mul (ContDiff.log (contDiff_const.add
      (contDiffGt.comp (mapOfAppendLengthEqZero.restrictScalars ℝ).contDiff)) fun q => ?_)
    have : 0 ≤ detIdentity (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    change 1 + detIdentity (Fin.tail q) ≠ 0
    positivity
  · intro q hq
    rcases hloc q hq with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ((realInProof_40.comp continuousTail).continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
    · exact (continuous_const.continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
  · intro q hq
    have hN : 0 ≤ detIdentity (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    have hAddLeB : 0 ≤ k (Fin.tail q) := by
      simp only [hk]
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    refine ⟨Set.indicator_nonneg (fun q' _ => ?_) q, fun v => ⟨?_, ?_⟩⟩
    · have : 0 ≤ detIdentity (Fin.tail q') := Finset.sum_nonneg fun _ _ => by positivity
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hV : 0 ≤ detIdentity (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
      exact le_trans (by positivity) (detIdentityLeLog hL hl q v)
    · rcases hloc q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : fderivInProof_2 (S.indicator fun q => g (Fin.tail q)) q v = fderivInProof_2 g (Fin.tail q) (Fin.tail v) := by
          rw [← tailIdentity_6 (hgcImpl.differentiable (by simp)).differentiableAt v]
          simp only [fderivInProof_2, h1.fderiv_eq]
        rw [hd, h2.eq_of_nhds]
        refine (normLeDetIdentity_4 g (Fin.tail q) (Fin.tail v)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (detIdentityLeLog hL hl q v) hAddLeB)
        simp only [hk]
        field_simp
      · have hd : fderivInProof_2 (S.indicator fun q => g (Fin.tail q)) q v = 0 := by
          simp only [fderivInProof_2, h1.fderiv_eq]; simp
        rw [hd, h2.eq_of_nhds]
        simp

end Arithmetic.Hyperbolic.DifferentiableOneSupportFderivTheory
