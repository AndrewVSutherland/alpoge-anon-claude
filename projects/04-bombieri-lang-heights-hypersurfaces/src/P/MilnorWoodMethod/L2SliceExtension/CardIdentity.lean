import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace smoothHypersurfacesEffectiveForm

open Filter Topology Metric
open scoped ContDiff

def polynomialIdentity_2 (w : ℂ) : ℝ := Real.smoothTransition (8 * ‖w‖ ^ 2 - 1)

def cardIdentity (w : ℂ) : ℂ := -((polynomialIdentity_2 w : ℂ) * w⁻¹)

lemma polynomialIdentityEqZero_10 {w : ℂ} (hw : ‖w‖ ^ 2 < 1 / 8) : polynomialIdentity_2 w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma relBound_55 {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) : polynomialIdentity_2 w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma contDiffPolynomialIdentity : ContDiff ℝ ∞ polynomialIdentity_2 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

lemma contDiffCardIdentity : ContDiff ℝ ∞ cardIdentity := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · have hU : IsOpen {u : ℂ | ‖u‖ ^ 2 < 1 / 8} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hmem : w ∈ {u : ℂ | ‖u‖ ^ 2 < 1 / 8} := by simp [hw]
    have logHeightLeFinrank : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 w] cardIdentity := by
      filter_upwards [hU.mem_nhds hmem] with u hu
      simp [cardIdentity, polynomialIdentityEqZero_10 hu]
    exact contDiffAt_const.congr_of_eventuallyEq logHeightLeFinrank.symm
  · have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (polynomialIdentity_2 u : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp contDiffPolynomialIdentity).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => u⁻¹) w := contDiffAt_inv ℝ hw
    exact (h1.mul h2).neg

lemma contDiffGtCardIdentity (ε : ℝ) : ContDiff ℝ ∞ (fun z : ℂ => ε⁻¹ • cardIdentity (ε⁻¹ • z)) :=
  (contDiffCardIdentity.comp (contDiff_const_smul ε⁻¹)).const_smul ε⁻¹

lemma cardIdentityEqPolynomialIdentity (w : ℂ) : 1 + w * cardIdentity w = ((1 - polynomialIdentity_2 w : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have : polynomialIdentity_2 0 = 0 := polynomialIdentityEqZero_10 (by simp)
    simp [cardIdentity, this]
  · simp only [cardIdentity]
    have : w * -((polynomialIdentity_2 w : ℂ) * w⁻¹) = -(polynomialIdentity_2 w : ℂ) := by field_simp
    rw [this]; push_cast; ring

lemma hyperbolicEqZero {w : ℂ} (hw : 1 / 2 < ‖w‖) : Hyperbolic.fderivInProof_2 cardIdentity w 1 = 0 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
  have hU : IsOpen {u : ℂ | 1 / 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have logHeightLeFinrank : cardIdentity =ᶠ[𝓝 w] fun u => -u⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with u hu
    simp [cardIdentity, relBound_55 (le_of_lt hu)]
  have hd : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => -u⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(-(w ^ 2)⁻¹))).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw0).neg).hasFDerivAt.restrictScalars ℝ
  rw [Hyperbolic.fderivInProof_2, logHeightLeFinrank.fderiv_eq, hd.fderiv]
  simp
  ring_nf
  simp [Complex.I_sq]

lemma hyperbolicNonneg : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖Hyperbolic.fderivInProof_2 cardIdentity w 1‖ ≤ B := by
  have hc : Continuous fun w => fderiv ℝ cardIdentity w :=
    contDiffCardIdentity.continuous_fderiv (by simp)
  have hg : Continuous fun w => Hyperbolic.fderivInProof_2 cardIdentity w 1 := by
    unfold Hyperbolic.fderivInProof_2
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact (hC w (by simpa using hw)).trans (le_max_left _ _)
  · rw [hyperbolicEqZero (by linarith)]; simp

end smoothHypersurfacesEffectiveForm

theorem smoothHypersurfacesEffectiveForm : CutOutInWeightFinrankCondition := by
  intro _
  obtain ⟨B, hB0, hB⟩ := L2Extension.smoothHypersurfacesEffectiveForm.hyperbolicNonneg
  refine ⟨B, fun ε hε => ⟨fun z => ε⁻¹ • L2Extension.smoothHypersurfacesEffectiveForm.cardIdentity (ε⁻¹ • z), ?_, fun z => ?_⟩⟩
  · exact L2Extension.smoothHypersurfacesEffectiveForm.contDiffGtCardIdentity ε
  have key : 1 + z * (ε⁻¹ • L2Extension.smoothHypersurfacesEffectiveForm.cardIdentity (ε⁻¹ • z))
      = ((1 - L2Extension.smoothHypersurfacesEffectiveForm.polynomialIdentity_2 (ε⁻¹ • z) : ℝ) : ℂ) := by
    rw [mul_smul_comm, ← smul_mul_assoc, L2Extension.smoothHypersurfacesEffectiveForm.cardIdentityEqPolynomialIdentity]
  have hm := (L2Extension.smoothHypersurfacesEffectiveForm.contDiffCardIdentity.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt
  have hi : HasFDerivAt (fun x : ℂ => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hh : HasFDerivAt (fun z => ε⁻¹ • L2Extension.smoothHypersurfacesEffectiveForm.cardIdentity (ε⁻¹ • z))
      (ε⁻¹ • (fderiv ℝ L2Extension.smoothHypersurfacesEffectiveForm.cardIdentity (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hm.comp z hi).const_smul ε⁻¹
  have hd : Hyperbolic.fderivInProof_2 (fun z => ε⁻¹ • L2Extension.smoothHypersurfacesEffectiveForm.cardIdentity (ε⁻¹ • z)) z 1
      = ((ε⁻¹) ^ 2 : ℝ) • Hyperbolic.fderivInProof_2 L2Extension.smoothHypersurfacesEffectiveForm.cardIdentity (ε⁻¹ • z) 1 := by
    rw [Hyperbolic.fderivInProof_2, Hyperbolic.fderivInProof_2, hh.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨?_, ?_, fun hz => ?_⟩
  · rw [key, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := Real.smoothTransition.nonneg (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    simp only [L2Extension.smoothHypersurfacesEffectiveForm.polynomialIdentity_2]
    constructor <;> linarith
  · rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε⁻¹) ^ 2 * ‖Hyperbolic.fderivInProof_2 L2Extension.smoothHypersurfacesEffectiveForm.cardIdentity (ε⁻¹ • z) 1‖ ≤ (ε⁻¹) ^ 2 * B := by
          gcongr; exact hB _
      _ = B / ε ^ 2 := by field_simp
  · rw [key, L2Extension.smoothHypersurfacesEffectiveForm.relBound_55]
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [le_inv_mul_iff₀ hε]
      linarith

end Arithmetic.MilnorWood.L2Extension
