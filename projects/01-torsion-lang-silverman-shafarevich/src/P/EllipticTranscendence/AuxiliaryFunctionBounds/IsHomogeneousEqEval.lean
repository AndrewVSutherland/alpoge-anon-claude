import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

open Complex Set Filter Topology

noncomputable def isHomogeneousEqEval (g s : ℂ → ℂ) (z : ℂ) : ℂ :=
  if s z = 0 then deriv g z / deriv s z else g z / s z

theorem dslopeEq {g s : ℂ → ℂ} {z : ℂ} (h : s z ≠ 0) : isHomogeneousEqEval g s z = g z / s z := by
  simp [isHomogeneousEqEval, h]

theorem derivIdentity_9 {g s : ℂ → ℂ} {z : ℂ} (h : s z = 0) :
    isHomogeneousEqEval g s z = deriv g z / deriv s z := by
  simp [isHomogeneousEqEval, h]

theorem mulIdentity_455 {g s : ℂ → ℂ} {z : ℂ} (hg : s z = 0 → g z = 0) : s z * isHomogeneousEqEval g s z = g z := by
  by_cases h : s z = 0
  · simp [h, hg h]
  · rw [dslopeEq h]; field_simp

theorem differentiableAtInProof_26 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U) {z : ℂ} (hz : z ∈ U)
    (hzeroImpl : s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableAt ℂ (isHomogeneousEqEval g s) z := by
  have mvPolynomialEval_44 : U ∈ 𝓝 z := hU.mem_nhds hz
  by_cases h0 : s z = 0
  · obtain ⟨hgzImpl, hds⟩ := hzeroImpl h0
    have dg : DifferentiableOn ℂ (dslope g z) U := (Complex.differentiableOn_dslope mvPolynomialEval_44).2 hg
    have morSubalgebraEndGt : DifferentiableOn ℂ (dslope s z) U := (Complex.differentiableOn_dslope mvPolynomialEval_44).2 hs
    have realInProof_156 : dslope s z z ≠ 0 := by rw [dslope_same]; exact hds
    have hcont : ContinuousAt (dslope s z) z := (morSubalgebraEndGt.differentiableAt mvPolynomialEval_44).continuousAt
    have logHeightLeFinrank : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 := hcont.eventually_ne realInProof_156
    have heq : isHomogeneousEqEval g s =ᶠ[𝓝 z] fun w => dslope g z w / dslope s z w := by
      filter_upwards [logHeightLeFinrank] with w hw
      by_cases hwz : w = z
      · subst hwz; rw [derivIdentity_9 h0, dslope_same, dslope_same]
      · have hWEqSubtype_2 : w - z ≠ 0 := sub_ne_zero.2 hwz
        have hMulMemAdjoin : s w ≠ 0 := by
          intro hMulMemAdjoin; apply hw
          rw [dslope_of_ne _ hwz, slope_def_module, hMulMemAdjoin, h0]; simp
        rw [dslopeEq hMulMemAdjoin, dslope_of_ne _ hwz, dslope_of_ne _ hwz, slope_def_module,
          slope_def_module, hgzImpl, h0]
        simp only [sub_zero, smul_eq_mul]
        field_simp
    exact ((dg.differentiableAt mvPolynomialEval_44).div (morSubalgebraEndGt.differentiableAt mvPolynomialEval_44) realInProof_156).congr_of_eventuallyEq heq
  · have hcont : ContinuousAt s z := (hs.differentiableAt mvPolynomialEval_44).continuousAt
    have logHeightLeFinrank : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hcont.eventually_ne h0
    have heq : isHomogeneousEqEval g s =ᶠ[𝓝 z] fun w => g w / s w := by
      filter_upwards [logHeightLeFinrank] with w hw; rw [dslopeEq hw]
    exact ((hg.differentiableAt mvPolynomialEval_44).div (hs.differentiableAt mvPolynomialEval_44) h0).congr_of_eventuallyEq heq

theorem differentiableOnInProof_10 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (hzeroImpl : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0) : DifferentiableOn ℂ (isHomogeneousEqEval g s) U :=
  fun z hz => (differentiableAtInProof_26 hU hg hs hz (hzeroImpl z hz)).differentiableWithinAt

theorem continuousOnInProof_16 {g s : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : DifferentiableOn ℂ s U)
    (constantHImpl : ContinuousOn g F) (hscImpl : Continuous s)
    (hzeroImpl : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ F, z ∉ U → s z ≠ 0) : ContinuousOn (isHomogeneousEqEval g s) F := by
  intro z hz
  by_cases hzUImpl : z ∈ U
  · exact (differentiableAtInProof_26 hU hg hs hzUImpl (hzeroImpl z hzUImpl)).continuousAt.continuousWithinAt
  · have h0 := hout z hz hzUImpl
    have logHeightLeFinrank : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hscImpl.continuousAt.eventually_ne h0
    have heq : isHomogeneousEqEval g s =ᶠ[𝓝[F] z] fun w => g w / s w := by
      filter_upwards [nhdsWithin_le_nhds logHeightLeFinrank] with w hw; rw [dslopeEq hw]
    exact ((constantHImpl z hz).div hscImpl.continuousAt.continuousWithinAt h0).congr_of_eventuallyEq heq
      (dslopeEq h0)

theorem diffContOnClInProof_2 {g s : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hs : Differentiable ℂ s)
    (constantHImpl : ContinuousOn g (closure U))
    (hzeroImpl : ∀ z ∈ U, s z = 0 → g z = 0 ∧ deriv s z ≠ 0)
    (hout : ∀ z ∈ closure U, z ∉ U → s z ≠ 0) : DiffContOnCl ℂ (isHomogeneousEqEval g s) U :=
  ⟨differentiableOnInProof_10 hU hg hs.differentiableOn hzeroImpl,
    continuousOnInProof_16 hU hg hs.differentiableOn constantHImpl hs.continuous hzeroImpl hout⟩

end IsogenyEstimates.TranscendenceMethod.DerivSinhTheory
