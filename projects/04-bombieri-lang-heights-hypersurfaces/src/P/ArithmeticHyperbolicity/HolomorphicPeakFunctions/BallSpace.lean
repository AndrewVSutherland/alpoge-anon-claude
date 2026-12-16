import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section
open Metric Set Filter Topology
open scoped ContDiff

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.IsClosedIicFderivFunSumTheory
open Arithmetic.Hyperbolic

private theorem fderivIdentity_12 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι)
    (f : ι → E → ℝ) {y : E} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) (v : E) :
    fderivInProof (fun z => ∑ i ∈ s, f i z) y v = ∑ i ∈ s, fderivInProof (f i) y v := by
  have logHeightLeFinrank : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (f i) z := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(hf i hi).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) =ᶠ[𝓝 y] fun z => ∑ i ∈ s, fderiv ℝ (f i) z := by
    filter_upwards [logHeightLeFinrank] with z hz
    exact fderiv_fun_sum hz
  have h2 : fderiv ℝ (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) y = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) y := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_sum fun i hi => ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  simp only [fderivInProof, h2, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

private def coordImpl {n : ℕ} (j : Fin n) : Space n →L[ℂ] Space 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj j

private theorem detIdentityEqNorm_3 {n : ℕ} (j : Fin n) (y : Space n) : detIdentity (coordImpl j y) = ‖y j‖ ^ 2 := by
  simp [detIdentity, coordImpl]

private theorem contDiffGt (m : ℕ) : ContDiff ℝ ∞ (detIdentity : Space m → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem valueNonneg_9 {m : ℕ} (u : Space m) : 0 ≤ detIdentity u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem hasDerivAtGtPow_2 {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => (R ^ 2 - s)⁻¹) ((R ^ 2 - t) ^ 2)⁻¹ t := by
  have h := ((hasDerivAt_id t).const_sub (R ^ 2)).inv (sub_ne_zero.2 (ne_of_gt ht))
  convert h using 1
  · ext s
    simp
  · simp

private theorem hasDerivAtGtPow_5 {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => ((R ^ 2 - s) ^ 2)⁻¹) (2 * (R ^ 2 - t) / ((R ^ 2 - t) ^ 2) ^ 2) t := by
  have hNeInProof : (R ^ 2 - t) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt ht))
  have h1 : HasDerivAt (fun s => R ^ 2 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (R ^ 2)
  have h3 := (h1.pow 2).inv hNeInProof
  convert h3 using 1
  norm_num

private theorem derivNonneg_2 {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (fun s => (R ^ 2 - s)⁻¹) t := by
  rw [(hasDerivAtGtPow_2 ht).deriv]
  positivity

private theorem derivNonneg_3 {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (deriv fun s => (R ^ 2 - s)⁻¹) t := by
  have logHeightLeFinrank : deriv (fun s => (R ^ 2 - s)⁻¹) =ᶠ[𝓝 t] fun s => ((R ^ 2 - s) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (hasDerivAtGtPow_2 hs).deriv
  rw [logHeightLeFinrank.deriv_eq, (hasDerivAtGtPow_5 ht).deriv]
  have : 0 < R ^ 2 - t := sub_pos.2 ht
  positivity

theorem ballSpace (hL : SpaceContDiffAtCondition) {n : ℕ} {R : ℝ} (hR : 0 < R) :
    IsOpenContDiffOnCondition (ball (0 : Space n) R) := by
  obtain ⟨-, hcomp, hchain, hContDiffEqContDiffId⟩ := hL
  set χ : ℝ → ℝ := fun s => (R ^ 2 - s)⁻¹ with hχ
  set f : Fin n → Space n → ℝ := fun j => detIdentity ∘ coordImpl j with hf
  have hAevalIdentity_36 : ∀ j y, f j y = ‖y j‖ ^ 2 := fun j y => detIdentityEqNorm_3 j y
  have hContDiffIdentity_4 : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    (contDiffGt 1).comp ((coordImpl j).contDiff.restrict_scalars ℝ)
  have hlt : ∀ y ∈ ball (0 : Space n) R, ∀ j, f j y < R ^ 2 := by
    intro y hy j
    rw [hAevalIdentity_36]
    have h1 : ‖y j‖ < R := lt_of_le_of_lt (norm_le_pi_norm y j) (by simpa using hy)
    exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
  have hContDiffAtIdentity_16 : ∀ t, t < R ^ 2 → ContDiffAt ℝ ∞ χ t := fun t ht =>
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (ne_of_gt ht))
  have htermImpl : ∀ y ∈ ball (0 : Space n) R, ∀ j, ContDiffAt ℝ ∞ (χ ∘ f j) y := fun y hy j =>
    (hContDiffAtIdentity_16 _ (hlt y hy j)).comp y (hContDiffIdentity_4 j).contDiffAt
  refine ⟨isOpen_ball, fun y => ∑ j, (χ ∘ f j) y, ?_, ?_, ?_⟩
  · intro y hy
    exact (ContDiffAt.sum fun j _ => htermImpl y hy j).contDiffWithinAt
  · intro y hy v
    rw [fderivIdentity_12 Finset.univ (fun j => χ ∘ f j) (fun j _ => (htermImpl y hy j).of_le (by simp))]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hchain (Space n) χ (f j) y v ((hContDiffIdentity_4 j).contDiffAt.of_le (by simp))
      ((hContDiffAtIdentity_16 _ (hlt y hy j)).of_le (by simp))]
    have hBallMembership_4 : 0 ≤ fderivInProof (f j) y v := by
      rw [hf, hcomp (Space n) (Space 1) detIdentity (coordImpl j) y v ((contDiffGt 1).contDiffAt.of_le (by simp))
        ((coordImpl j).analyticAt y), (hContDiffEqContDiffId 1 _ _).1]
      exact valueNonneg_9 _
    have := derivNonneg_2 (hlt y hy j)
    have := derivNonneg_3 (hlt y hy j)
    positivity
  · intro a
    set A := max a 1 with hA
    set r := Real.sqrt (R ^ 2 - A⁻¹) with hr
    have hToRealEqENNReal : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hrR : r < R := (Real.sqrt_lt' hR).2 (by have := inv_pos.2 hToRealEqENNReal; linarith)
    have hsub : {y ∈ ball (0 : Space n) R | ∑ j, (χ ∘ f j) y ≤ a} ⊆ closedBall 0 r := by
      rintro y ⟨hy, hya⟩
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      have hpos : ∀ k, 0 < R ^ 2 - f k y := fun k => sub_pos.2 (hlt y hy k)
      have hle : (χ ∘ f j) y ≤ A := by
        refine le_trans ?_ (le_trans hya (le_max_left _ _))
        exact Finset.single_le_sum (f := fun k => (χ ∘ f k) y)
          (fun k _ => inv_nonneg.2 (hpos k).le) (Finset.mem_univ j)
      have h2 : A⁻¹ ≤ R ^ 2 - f j y := by
        have := (inv_le_comm₀ (hpos j) hToRealEqENNReal).1 hle
        exact this
      rw [hAevalIdentity_36] at h2
      have h3 := Real.abs_le_sqrt (x := ‖y j‖) (y := R ^ 2 - A⁻¹) (by linarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at h3
    have hcont : ContinuousOn (fun y => ∑ j, (χ ∘ f j) y) (closedBall (0 : Space n) r) := by
      intro y hy
      have hy' : y ∈ ball (0 : Space n) R := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR)
      exact (ContDiffAt.sum fun j _ => htermImpl y hy' j).continuousAt.continuousWithinAt
    have hclosed := hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic (t := Iic a)
    refine (isCompact_closedBall (0 : Space n) r).of_isClosed_subset ?_ ?_
    · convert hclosed using 1
      ext y
      constructor
      · intro hy
        exact ⟨hsub hy, hy.2⟩
      · rintro ⟨hy, hya⟩
        exact ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR), hya⟩
    · exact hsub

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.IsClosedIicFderivFunSumTheory
