import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.SinhCosh

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

open Complex Set Filter Topology Metric

theorem elimNodeLtOfLtOfLe : IsogenyEstimates.TranscendenceMethod.A.OddDifferentiableOnCondition := by
  intro φ Y M ε n hodd logInProof_151 hε hd hper hM elimNode t ht
  obtain ⟨p, hp⟩ := hodd
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) logInProof_151
  have hM0Impl : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp; linarith))
  have hclU : closure (im ⁻¹' Ioo (-Y) Y) = {t : ℂ | |t.im| ≤ Y} := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
    ext z; simp [abs_le]
  have hUo : IsOpen (im ⁻¹' Ioo (-Y) Y) := isOpen_Ioo.preimage continuous_im
  have hUS : im ⁻¹' Ioo (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by rw [← hclU]; exact subset_closure
  have hNatDegreeLeN_2 : Differentiable ℂ (rangeRangeExp φ p n) := by unfold rangeRangeExp rangeExp_3; fun_prop
  have hsdImpl : Differentiable ℂ (sinInProof_2 n) := fun z => (hasDerivAtSin n z).differentiableAt
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => φ w - rangeRangeExp φ p n w := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g (im ⁻¹' Ioo (-Y) Y) := by
    rw [hg]; exact (hd.mono hUS).sub hNatDegreeLeN_2.differentiableOn
  have hgcImpl : ContinuousOn g (closure (im ⁻¹' Ioo (-Y) Y)) := by
    rw [hclU, hg]; exact hd.continuousOn.sub hNatDegreeLeN_2.continuous.continuousOn
  have hDerivWeierstrassPIdentity : ∀ w : ℂ, |w.im| ≤ Y → g (w + 1) = g w := by
    intro w hw; rw [hg]; simp only [addIdentity_477, hper w hw]
  have hFrontier : ∀ z, sinInProof_2 n z = 0 → g z = 0 := by
    intro z hz; rw [hg]; exact (subIdentity_133 φ hp hY.le hper hz).1
  have hzUImpl : ∀ z, sinInProof_2 n z = 0 → z ∈ im ⁻¹' Ioo (-Y) Y := by
    intro z hz
    have := (subIdentity_133 φ hp hY.le hper hz).2
    simp only [mem_preimage, mem_Ioo, this]; constructor <;> linarith
  have hzeroImpl : ∀ z ∈ im ⁻¹' Ioo (-Y) Y, sinInProof_2 n z = 0 → g z = 0 ∧ deriv (sinInProof_2 n) z ≠ 0 :=
    fun z _ hz => ⟨hFrontier z hz, derivNeZero_5 hn hz⟩
  have hout : ∀ z ∈ closure (im ⁻¹' Ioo (-Y) Y), z ∉ im ⁻¹' Ioo (-Y) Y → sinInProof_2 n z ≠ 0 :=
    fun z _ hz h0 => hz (hzUImpl z h0)
  have nextCoeffInProof := diffContOnClInProof_2 hUo hgd hsdImpl hgcImpl hzeroImpl hout
  have hcont : ContinuousOn (isHomogeneousEqEval g (sinInProof_2 n)) {t : ℂ | |t.im| ≤ Y} := hclU ▸ nextCoeffInProof.continuousOn
  have hanti : ∀ u : ℂ, |u.im| ≤ Y → isHomogeneousEqEval g (sinInProof_2 n) (u + 1) = - isHomogeneousEqEval g (sinInProof_2 n) u := by
    intro u hu
    by_cases hs0 : sinInProof_2 n u = 0
    · have hUBound_3 := hzUImpl u hs0
      have hs1 : sinInProof_2 n (u + 1) = 0 := by rw [addEqIcc hp, hs0, neg_zero]
      rw [derivIdentity_9 hs1, derivIdentity_9 hs0]
      have torsionPoints : deriv g (u + 1) = deriv g u := by
        rw [← deriv_comp_add_const]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hUo.mem_nhds hUBound_3] with x hx
        exact hDerivWeierstrassPIdentity x (hUS hx)
      rw [torsionPoints, derivIdentity_11 hp, div_neg]
    · have hs1 : sinInProof_2 n (u + 1) ≠ 0 := by rw [addEqIcc hp]; exact neg_ne_zero.2 hs0
      rw [dslopeEq hs1, dslopeEq hs0,           hDerivWeierstrassPIdentity u hu, addEqIcc hp, div_neg]
  have hSinIdentity : ∀ m : ℕ, ∀ u : ℂ, |u.im| ≤ Y → ‖isHomogeneousEqEval g (sinInProof_2 n) (u + m)‖ = ‖isHomogeneousEqEval g (sinInProof_2 n) u‖ := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      have hk : |(u + (k : ℂ)).im| ≤ Y := by simpa using hu
      rw [Nat.cast_succ, ← add_assoc, hanti _ hk, norm_neg, ih u hu]

  obtain ⟨subfieldInProof, aevalPderiv_5⟩ : ∃ subfieldInProof : ℝ, ∀ z ∈ (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y), ‖isHomogeneousEqEval g (sinInProof_2 n) z‖ ≤ subfieldInProof := by
    have hIccEqBy : re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by
      intro z hz; simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      show |z.im| ≤ Y
      exact abs_le.2 hz.2
    have hIsCompactEqBy : IsCompact (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y) := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)) ?_
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + Y)).subset ?_
      intro z hz
      simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h1 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, hz.1.2⟩
      have h2 : |z.im| ≤ Y := abs_le.2 hz.2
      linarith
    exact hIsCompactEqBy.exists_bound_of_continuousOn (hcont.mono hIccEqBy)
  have hbound : ∀ z : ℂ, |z.im| ≤ Y → ‖isHomogeneousEqEval g (sinInProof_2 n) z‖ ≤ subfieldInProof := by
    intro z hz
    have hz0Impl : z - (⌊z.re⌋ : ℂ) ∈ re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y := by
      have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Complex.sub_re, Complex.sub_im,
        Complex.intCast_re, Complex.intCast_im, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hz⟩
    have hSubIdentity_58 : |(z - (⌊z.re⌋ : ℂ)).im| ≤ Y := by simpa using hz
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg ⌊z.re⌋
    · have : z = (z - (⌊z.re⌋ : ℂ)) + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [this, hSinIdentity m _ hSubIdentity_58]; exact aevalPderiv_5 _ hz0Impl
    · have : z - (⌊z.re⌋ : ℂ) = z + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [← hSinIdentity m z hz, ← this]; exact aevalPderiv_5 _ hz0Impl
  have hsh : 0 < Real.sinh (Real.pi * n * Y) := Real.sinh_pos_iff.2 (by positivity)
  have hbdry : ∀ z : ℂ, |z.im| = Y →
      ‖isHomogeneousEqEval g (sinInProof_2 n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hlowImpl := sinhLeSin n z
    have habs : |Real.sinh (Real.pi * n * z.im)| = Real.sinh (Real.pi * n * Y) := by
      rcases abs_eq (hY.le) |>.1 hz with h | h
      · rw [h, abs_of_pos hsh]
      · rw [h, mul_neg, Real.sinh_neg, abs_neg, abs_of_pos hsh]
    rw [habs] at hlowImpl
    have hs0 : sinInProof_2 n z ≠ 0 := by intro h0; rw [h0, norm_zero] at hlowImpl; linarith
    rw [dslopeEq hs0, norm_div]
    have hgzImpl : ‖g z‖ ≤ M + n * ε * Real.exp (Real.pi * n * Y) := by
      rw [hg]
      have h1 := norm_sub_le (φ z) (rangeRangeExp φ p n z)
      have h2 := hM z (le_of_eq hz)
      have h3 := normLeExp_21 φ hp elimNode z
      have h4 : Real.exp (2 * Real.pi * p * |z.im|) ≤ Real.exp (Real.pi * n * Y) := by
        apply Real.exp_le_exp.2
        rw [hz]
        have : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
        rw [this]; nlinarith [Real.pi_pos]
      have h5 : n * ε * Real.exp (2 * Real.pi * p * |z.im|) ≤ n * ε * Real.exp (Real.pi * n * Y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      simp only
      linarith
    have hA : 0 ≤ M + n * ε * Real.exp (Real.pi * n * Y) := le_trans (norm_nonneg _) hgzImpl
    rw [div_le_div_iff₀ (by linarith) hsh]
    nlinarith [norm_nonneg (g z), mul_le_mul_of_nonneg_left hlowImpl hA]
  have hPL : ∀ z : ℂ, |z.im| ≤ Y →
      ‖isHomogeneousEqEval g (sinInProof_2 n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hz' := abs_le.1 hz
    refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) nextCoeffInProof ?_ ?_ ?_ hz'.1 hz'.2
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      simp only [zero_mul, Real.exp_zero]
      refine Asymptotics.IsBigO.of_bound subfieldInProof ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      rw [norm_one, mul_one]; exact hbound w (hUS hw)
    · intro w hw; exact hbdry w (by rw [hw, abs_neg, abs_of_pos hY])
    · intro w hw; exact hbdry w (by rw [hw, abs_of_pos hY])

  have htS : |t.im| ≤ Y := ht.trans logInProof_151
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    have := (le_div_iff₀ hnR).1 ht; linarith
  have hrepr : φ t = rangeRangeExp φ p n t + sinInProof_2 n t * isHomogeneousEqEval g (sinInProof_2 n) t := by
    rw [mulIdentity_455 (hFrontier t), hg]; ring
  have elimInProof_170 : ‖rangeRangeExp φ p n t‖ ≤ 24 * n * ε := by
    refine (normLeExp_21 φ hp elimNode t).trans ?_
    have h1 : Real.exp (2 * Real.pi * p * |t.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.2
      have hnn : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      have : (2 * p : ℝ) * |t.im| ≤ 1 := by rw [hnn] at hnt; nlinarith [abs_nonneg t.im]
      nlinarith [Real.pi_pos]
    have h2 := expStrictBound_11
    calc n * ε * Real.exp (2 * Real.pi * p * |t.im|) ≤ n * ε * 24 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 24 * n * ε := by ring
  have hst : ‖sinInProof_2 n t‖ ≤ 12 := by
    refine (sinLeCosh n t).trans (le_trans (Real.cosh_le_cosh.2 ?_) coshBound)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnR]
    nlinarith [Real.pi_pos]
  have hFinrankIdentity := hPL t htS
  rw [hrepr]
  calc ‖rangeRangeExp φ p n t + sinInProof_2 n t * isHomogeneousEqEval g (sinInProof_2 n) t‖
      ≤ ‖rangeRangeExp φ p n t‖ + ‖sinInProof_2 n t‖ * ‖isHomogeneousEqEval g (sinInProof_2 n) t‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 24 * n * ε + 12 * ((M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)) :=
        add_le_add elimInProof_170 (mul_le_mul hst hFinrankIdentity (norm_nonneg _) (by norm_num))
    _ = 24 * n * ε + 12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
        rw [mul_div_assoc]

end IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

namespace IsogenyEstimates.TranscendenceMethod

theorem sinhInProof : IsogenyEstimates.TranscendenceMethod.A.OddDifferentiableOnCondition := IsogenyEstimates.TranscendenceMethod.DerivSinhTheory.elimNodeLtOfLtOfLe

end IsogenyEstimates.TranscendenceMethod
