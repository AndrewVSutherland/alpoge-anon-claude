import Mathlib
import P.EllipticTranscendence.PeriodLattices.MeromorphicAtHball
import P.EllipticTranscendence.PeriodLattices.EvalEvalGerm
import P.EllipticTranscendence.PeriodLattices.SubIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

noncomputable section

theorem addEqExp_10 (u : ℂ) (y : ℝ) :
    eeImpl (u + Complex.I * y) = (Real.exp (-2 * Real.pi * y) : ℂ) * eeImpl u := by
  unfold eeImpl
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I

theorem expStrictBound_3 {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → Real.exp (-2 * Real.pi * y) < ε := by
  obtain ⟨Y, hY0Impl, hY⟩ := normBoundInProof_22 hε
  refine ⟨Y, hY0Impl, fun y hy => ?_⟩
  have h := hY (Complex.I * y) (by simpa using hy)
  rwa [normEqExp, show (Complex.I * (y : ℂ)).im = y by simp] at h

theorem argEqQ (q : ℂ) (hq : q ≠ 0) (c : ℕ) :
    eeImpl (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) = q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have differentiableOnEqExp : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have key : 2 * (Real.pi : ℂ) * Complex.I * (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.log q + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [differentiableOnEqExp]
    push_cast
    field_simp
    linear_combination (-(Real.log ‖q‖ : ℂ)) * Complex.I_mul_I
  unfold eeImpl
  rw [key, Complex.exp_add, Complex.exp_log hq, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem logIdentity_84 {q : ℂ} (hq : q ≠ 0) :
    ∃ u : ℂ, eeImpl u = q ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ u.im = -Real.log ‖q‖ / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  by_cases ha : q.arg < 0
  · refine ⟨_, argEqQ q hq 1, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : -(1 / 2 : ℝ) < q.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos ha hπ
      linarith
    · ring
  · refine ⟨_, argEqQ q hq 0, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : 0 ≤ q.arg / (2 * Real.pi) := div_nonneg (not_lt.mp ha) hπ.le
      linarith
    · have : q.arg / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      linarith
    · ring

theorem valueNeZero_234 (e : ℕ+) {f : idealMvPowerSeries} (hf : f ≠ 0) : hasDerivAtEqEta e f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hfg, -⟩ := ExistsEventuallyEqPowSmulNonzeroTheory.idealBound_2 f
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), instMulIdentityCard f (s ^ (e : ℕ)) = 0 := by
    have h0 := ExistsEventuallyEqPowSmulNonzeroTheory.powIdentity_143 e f
    rw [h] at h0
    filter_upwards [h0.symm.trans evalEvalEq] with s hs using hs
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g (s ^ (e : ℕ)) = 0 := by
    filter_upwards [h1, (ExistsEventuallyEqPowSmulNonzeroTheory.tendstoGtPow e (PNat.ne_zero e)).eventually hfg] with s h1 h2
    rw [← h2]
    exact h1
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact hf (ExistsEventuallyEqPowSmulNonzeroTheory.fEqZero_26 f (hfg.trans h3))
  · have h4 := (ExistsEventuallyEqPowSmulNonzeroTheory.tendstoGtPow_3 e (PNat.ne_zero e)).eventually h3
    obtain ⟨s, hs1, hs2Impl⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
    exact hs2Impl hs1

theorem existsAevalAevalRoots {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (hB : ∀ k, ∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B)
    (hY : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φ k q).im) :
    ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im := by
  classical
  choose evalFinrankIdentity topInProof_63 using hB
  choose matrixInProof_23 hMvPolynomialIdentity_47 hTotalDegreeLePow using hY
  obtain ⟨B, hB⟩ := yBound Finset.univ evalFinrankIdentity
  let s : Finset ℝ := insert 1 (Finset.univ.image matrixInProof_23)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B, s.min' hs, ?_, fun k q hq =>
    ⟨(topInProof_63 k q hq).trans (hB k (Finset.mem_univ _)), ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact hMvPolynomialIdentity_47 k
  · exact (s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).trans (hTotalDegreeLePow k q hq)

def submoduleMvPolynomial_11 {n : ℕ} (e : Fin n → ℕ) (φ : Fin n → ℂ → ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1))
    (hb : ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im) :
    cardCharZero n where
  e := e
  φ := φ
  B := Classical.choose hb
  y0Impl := Classical.choose (Classical.choose_spec hb)
  diff := hd
  bound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).1
  hValuePos_16 := (Classical.choose_spec (Classical.choose_spec hb)).1
  hBallBound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).2

theorem differentiableOnBound (φ : idealMvPowerSeries) (e' : ℕ) (h : 0 < e' ∨ 0 < (ev φ).im) :
    ∃ realInProof_133 : ℝ, ∀ y1Impl : ℝ, realInProof_133 ≤ y1Impl →
      DifferentiableOn ℂ (fun q => (e' : ℂ) * (Complex.I * y1Impl) +
        instMulIdentityCard φ ((Real.exp (-2 * Real.pi * y1Impl) : ℂ) * q)) (ball 0 1) ∧
      (∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(e' : ℂ) * (Complex.I * y1Impl) +
        instMulIdentityCard φ ((Real.exp (-2 * Real.pi * y1Impl) : ℂ) * q)‖ ≤ B) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((e' : ℂ) * (Complex.I * y1Impl) +
        instMulIdentityCard φ ((Real.exp (-2 * Real.pi * y1Impl) : ℂ) * q)).im := by
  obtain ⟨g, hg, hfg, -⟩ := ExistsEventuallyEqPowSmulNonzeroTheory.idealBound_2 φ
  set finsuppStrictBound := instMulIdentityCard φ 0 with argInProof_23
  have hw0 : finsuppStrictBound = ev φ := (ExistsEventuallyEqPowSmulNonzeroTheory.germValueRingHomEq φ).symm
  set δ : ℝ := if e' = 0 then finsuppStrictBound.im / 2 else 1 with hδ
  have hValuationEqZeroLtIff : 0 < δ := by
    simp only [hδ]
    split_ifs with he
    · rcases h with h | h
      · omega
      · rw [hw0]
        linarith
    · exact one_pos
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (instMulIdentityCard φ) x := by
    filter_upwards [hfg.eventuallyEq_nhds, hg.eventually_analyticAt] with x h1 h2
    exact h2.differentiableAt.congr_of_eventuallyEq h1
  have hcont : ∀ᶠ x in 𝓝 (0 : ℂ), ‖instMulIdentityCard φ x - finsuppStrictBound‖ < δ := by
    have hc0 : ContinuousAt (instMulIdentityCard φ) 0 := hdiff.self_of_nhds.continuousAt
    filter_upwards [hc0.eventually (Metric.ball_mem_nhds finsuppStrictBound hValuationEqZeroLtIff)] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hcont)
  obtain ⟨hLtMinOnePos, -, hElimEqBy⟩ := expStrictBound_3 (lt_min hr one_pos)
  refine ⟨max hLtMinOnePos (|finsuppStrictBound.im| + 2), fun y1Impl hy1 => ?_⟩
  set realInProof_37 := Real.exp (-2 * Real.pi * y1Impl) with expInProof_164
  have algebraMapInProof_148 : realInProof_37 < min r 1 := hElimEqBy y1Impl (le_trans (le_max_left _ _) hy1)
  have kInProof : 0 < realInProof_37 := Real.exp_pos _
  have hmem : ∀ q ∈ ball (0 : ℂ) 1, dist ((realInProof_37 : ℂ) * q) 0 < r := by
    intro q hq
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos kInProof]
    rw [mem_ball, dist_zero_right] at hq
    have : realInProof_37 * ‖q‖ ≤ realInProof_37 * 1 := mul_le_mul_of_nonneg_left hq.le kInProof.le
    linarith [min_le_left r 1]
  refine ⟨?_, ⟨‖(e' : ℂ) * (Complex.I * y1Impl)‖ + ‖finsuppStrictBound‖ + δ, fun q hq => ?_⟩, ⟨δ, hValuationEqZeroLtIff, fun q hq => ?_⟩⟩
  · intro q hq
    have h1 := (hball (hmem q hq)).1
    exact ((differentiableAt_const _).add
      (h1.comp q (differentiableAt_id.const_mul _))).differentiableWithinAt
  · have h2 := (hball (hmem q hq)).2
    have h3 : ‖instMulIdentityCard φ ((realInProof_37 : ℂ) * q)‖ ≤ ‖finsuppStrictBound‖ + ‖instMulIdentityCard φ ((realInProof_37 : ℂ) * q) - finsuppStrictBound‖ := norm_le_insert' _ _
    calc ‖(e' : ℂ) * (Complex.I * y1Impl) + instMulIdentityCard φ ((realInProof_37 : ℂ) * q)‖
        ≤ ‖(e' : ℂ) * (Complex.I * y1Impl)‖ + ‖instMulIdentityCard φ ((realInProof_37 : ℂ) * q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have h2 := (hball (hmem q hq)).2
    have h3 : |(instMulIdentityCard φ ((realInProof_37 : ℂ) * q) - finsuppStrictBound).im| ≤ ‖instMulIdentityCard φ ((realInProof_37 : ℂ) * q) - finsuppStrictBound‖ :=
      Complex.abs_im_le_norm _
    have himImpl : ((e' : ℂ) * (Complex.I * y1Impl) + instMulIdentityCard φ ((realInProof_37 : ℂ) * q)).im =
        e' * y1Impl + (instMulIdentityCard φ ((realInProof_37 : ℂ) * q)).im := by simp
    rw [himImpl]
    have h4 : finsuppStrictBound.im - δ ≤ (instMulIdentityCard φ ((realInProof_37 : ℂ) * q)).im := by
      have h5 := neg_abs_le (instMulIdentityCard φ ((realInProof_37 : ℂ) * q) - finsuppStrictBound).im
      rw [Complex.sub_im] at h5 h3
      linarith
    by_cases he : e' = 0
    · have hLe_2 : δ = finsuppStrictBound.im / 2 := by simp only [hδ, if_pos he]
      rw [hLe_2] at h4 ⊢
      rw [he]
      simp only [Nat.cast_zero, zero_mul,      zero_add]
      linarith
    · have hLe_2 : δ = 1 := by simp only [hδ, if_neg he]
      rw [hLe_2] at h4 ⊢
      have he1 : (1 : ℝ) ≤ e'     := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have hy : |finsuppStrictBound.im| + 2 ≤ y1Impl := le_trans (le_max_right _ _) hy1
      have hy0 : 0 ≤ y1Impl := by linarith [abs_nonneg finsuppStrictBound.im]
      nlinarith [neg_abs_le finsuppStrictBound.im, mul_le_mul_of_nonneg_right he1 hy0]

end

end JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory
