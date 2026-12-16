import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableOnLtNorm

open Metric Set Complex Real
open scoped ComplexConjugate Matrix

namespace Arithmetic.Hyperbolic.StepProofs.AnalyticOnNhdSphereCondition.IntervalIntegralConjContinuousOnTheory

private lemma conjIdentity_17 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : conj z = z⁻¹ := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

private lemma conjIdentity_23 {f g : ℂ → ℂ}
    (hfg : ∀ z ∈ sphere (0 : ℂ) 1, f z = conj (g z)) :
    (∮ z in C(0, 1), f z) = -conj (∮ z in C(0, 1), (z ^ 2)⁻¹ • g z) := by
  rw [circleIntegral.integral_congr zero_le_one hfg]
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
  congr 1
  ext θ
  have hs : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere _ zero_le_one _
  have hce := conjIdentity_17 hs
  have hNeInProof : circleMap 0 1 θ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hs⟩
  simp only [map_mul, map_inv₀, map_pow, conj_I, hce]
  field_simp

private lemma differentiableOnEqSphere_2 {w : ℂ → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hw : DifferentiableOn ℂ w {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hcoefImpl : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • w z) = 0) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 (1 / max r (1 / 2))) ∧ y 0 = 0 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, w z = conj (y z) := by
  set r₀ := max r (1 / 2) with hr₀
  have hLtMaxOfLtRightIdentity : 0 < r₀ := lt_max_of_lt_right (by norm_num)
  have hr₀r : r ≤ r₀ := le_max_left _ _
  have hTanhEqTanhLtOne : r₀ < 1 := max_lt hr (by norm_num)
  have hIdealEqPosOfNeZero : 0 < R := zero_lt_one.trans hR
  set y₀ : ℂ → ℂ := fun z => conj (w (conj z)⁻¹) with hy₀
  have hDifferentiableOnEqBy_4 : DifferentiableOn ℂ y₀ {z : ℂ | 1 / R < ‖z‖ ∧ ‖z‖ < 1 / r₀} := by
    intro z hz
    have hzpos : 0 < ‖z‖ := (one_div_pos.2 hIdealEqPosOfNeZero).trans hz.1
    have hz0Impl : z ≠ 0 := norm_pos_iff.1 hzpos
    have hmem : conj z⁻¹ ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
      have hn : ‖conj z⁻¹‖ = ‖z‖⁻¹ := by rw [Complex.norm_conj, norm_inv]
      refine ⟨?_, ?_⟩
      · rw [hn]
        have : r₀ < ‖z‖⁻¹ := by
          rw [lt_inv_comm₀ hLtMaxOfLtRightIdentity hzpos, ← one_div]; exact hz.2
        exact hr₀r.trans_lt this
      · rw [hn, inv_lt_comm₀ hzpos hIdealEqPosOfNeZero, ← one_div]; exact hz.1
    have hopen : IsOpen {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hWLeD : DifferentiableAt ℂ w (conj z⁻¹) := hw.differentiableAt (hopen.mem_nhds hmem)
    have h1 : DifferentiableAt ℂ (conj ∘ w ∘ conj) z⁻¹ := by
      simpa using hWLeD.conj_conj
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (conj ∘ w ∘ conj) z⁻¹) z :=
      h1.comp z (differentiableAt_inv hz0Impl)
    have heq : (fun z : ℂ => (conj ∘ w ∘ conj) z⁻¹) = y₀ := by
      funext x; simp [hy₀, map_inv₀]
    rw [heq] at h2
    exact h2.differentiableWithinAt
  have hint : ∀ n : ℕ, (∮ z in C(0, 1), z ^ n • y₀ z) = 0 := by
    intro n
    rw [conjIdentity_23 (g := fun z => conj z ^ n * w z)]
    · have : (∮ z in C(0, 1), (z ^ 2)⁻¹ • (conj z ^ n * w z)) =
          ∮ z in C(0, 1), (z ^ (n + 1 + 1))⁻¹ • w z := by
        refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
        have hce := conjIdentity_17 hz
        have hNeInProof : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩
        have h1 : z ^ n * z⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hNeInProof, one_pow]
        simp only [smul_eq_mul, hce]
        field_simp
        linear_combination (z ^ 2 * w z) * h1
      rw [this, hcoefImpl (n + 1), map_zero, neg_zero]
    · intro z hz
      have hce := conjIdentity_17 hz
      simp only [hy₀, smul_eq_mul, map_mul, map_pow, conj_conj]
      rw [hce, inv_inv]
  obtain ⟨F, finiteDimensionalInProof_43, hFeqImpl⟩ := CircleIntegralEqOfDifferentiableOnTheory.differentiableOnLtNorm (F := y₀)
    (r := 1 / R) (R := 1 / r₀) ((div_lt_one hIdealEqPosOfNeZero).2 hR)
    (by rw [lt_div_iff₀ hLtMaxOfLtRightIdentity]; linarith) hDifferentiableOnEqBy_4 hint
  have hsub : sphere (0 : ℂ) 1 ⊆ {z : ℂ | 1 / R < ‖z‖ ∧ ‖z‖ < 1 / r₀} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ofPred_eq, hz]
    exact ⟨(div_lt_one hIdealEqPosOfNeZero).2 hR, by rw [lt_div_iff₀ hLtMaxOfLtRightIdentity]; linarith⟩
  have encardEuclideanGeometry : ∀ z ∈ sphere (0 : ℂ) 1, w z = conj (F z) := by
    intro z hz
    rw [hFeqImpl (hsub hz), hy₀]
    simp only [conj_conj, conjIdentity_17 hz, inv_inv]
  refine ⟨F, finiteDimensionalInProof_43, ?_, encardEuclideanGeometry⟩
  have hclImpl : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / r₀) := by
    apply closedBall_subset_ball
    rw [lt_div_iff₀ hLtMaxOfLtRightIdentity]; linarith
  have hC := (finiteDimensionalInProof_43.mono hclImpl).circleIntegral_sub_inv_smul (c := 0) (R := 1)
    (mem_ball_self zero_lt_one)
  rw [conjIdentity_23 (g := fun z => z * w z)] at hC
  · have : (∮ z in C(0, 1), (z ^ 2)⁻¹ • (z * w z)) = ∮ z in C(0, 1), (z ^ (0 + 1))⁻¹ • w z := by
      refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
      have hNeInProof : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [this, hcoefImpl 0, map_zero, neg_zero] at hC
    exact (smul_eq_zero.1 hC.symm).resolve_left two_pi_I_ne_zero
  · intro z hz
    rw [encardEuclideanGeometry z hz, sub_zero, smul_eq_mul, map_mul, conj_conj, conjIdentity_17 hz]

private lemma continuousLinearMapProjEq {k : ℕ} {f : ℂ → Fin k → Fin k → ℂ}
    (hf : CircleIntegrable f 0 1) (i j : Fin k) :
    (∮ z in C(0, 1), f z) i j = ∮ z in C(0, 1), f z i j := by
  let L : (Fin k → Fin k → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)
  have h := L.intervalIntegral_comp_comm hf.out
  simp only [circleIntegral]
  simpa [L] using h.symm

theorem differentiableOnEqSphere {k : ℕ} {W : ℂ → Fin k → Fin k → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hW : DifferentiableOn ℂ W {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hcoefImpl : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0) :
    ∃ R' : ℝ, 1 < R' ∧ ∃ Y : ℂ → Fin k → Fin k → ℂ, DifferentiableOn ℂ Y (ball 0 R') ∧ Y 0 = 0 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, Matrix.of (W z) = (Matrix.of (Y z))ᴴ := by
  have hSphereMembership_2 : sphere (0 : ℂ) 1 ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ofPred_eq, hz]; exact ⟨hr, hR⟩
  have hentry : ∀ i j : Fin k, ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 (1 / max r (1 / 2))) ∧
      y 0 = 0 ∧ ∀ z ∈ sphere (0 : ℂ) 1, W z i j = conj (y z) := by
    intro i j
    refine differentiableOnEqSphere_2 hr hR ?_ fun n => ?_
    · exact differentiableOn_pi.1 (differentiableOn_pi.1 hW i) j
    · have hc : ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹ • W z) (sphere 0 1) := by
        refine ContinuousOn.smul (f := fun z : ℂ => (z ^ (n + 1))⁻¹) (g := W) ?_
          (hW.continuousOn.mono hSphereMembership_2)
        exact (continuousOn_pow _).inv₀ fun z hz =>
          pow_ne_zero _ (ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩)
      have := continuousLinearMapProjEq (hc.circleIntegrable zero_le_one) i j
      rw [hcoefImpl n] at this
      simpa using this.symm
  choose y distInProof_13 hy0 hyc using hentry
  refine ⟨1 / max r (1 / 2), ?_, fun z a b => y b a z, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (lt_max_of_lt_right (by norm_num))]
    simpa using max_lt hr (by norm_num : (1 : ℝ) / 2 < 1)
  · exact differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => distInProof_13 b a
  · funext a b; exact hy0 b a
  · intro z hz
    ext i j
    simp [Matrix.conjTranspose_apply, hyc i j z hz]

end Arithmetic.Hyperbolic.StepProofs.AnalyticOnNhdSphereCondition.IntervalIntegralConjContinuousOnTheory
