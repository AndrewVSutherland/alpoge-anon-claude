import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.ENNReal

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.OneOfOneLeSmoothTransitionTheory

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.LintegralAddRightOfRealOfNonposTheory
  Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.DerivExpFderivFunIdTheory

variable {n : ℕ}

def submoduleInProof_277 (y : Space n) : ℝ := Real.smoothTransition (16 / 3 * (1 / 4 - detIdentity y))

theorem contDiffSubmodule : ContDiff ℝ ∞ (submoduleInProof_277 : Space n → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiffGt))

theorem submoduleEqOne_4 {y : Space n} (hy : detIdentity y < 1 / 16) : submoduleInProof_277 y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem submoduleEqZero_16 {y : Space n} (hy : 1 / 4 ≤ detIdentity y) : submoduleInProof_277 y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem submoduleNonneg_5 (y : Space n) : 0 ≤ submoduleInProof_277 y ∧ submoduleInProof_277 y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem fderivEqZero_34 {y : Space n} (hy : detIdentity y < 1 / 16) : fderiv ℝ submoduleInProof_277 y = 0 := by
  have h : (submoduleInProof_277 : Space n → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    have ho : IsOpen {z : Space n | detIdentity z < 1 / 16} :=
      isOpen_lt (contDiffGt (n := n)).continuous continuous_const
    filter_upwards [ho.mem_nhds hy] with z hz using submoduleEqOne_4 hz
  rw [h.fderiv_eq, fderiv_const_apply]

theorem spaceNonneg : ∃ K, 0 ≤ K ∧ ∀ y : Space n, ‖fderiv ℝ submoduleInProof_277 y‖ ≤ K := by
  have hsupp : HasCompactSupport (submoduleInProof_277 : Space n → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1) fun y hy => submoduleEqZero_16 ?_
    have h1 : 1 < ‖y‖ := by simpa using hy
    nlinarith [normLeDetIdentity y]
  obtain ⟨K, hK⟩ := (contDiffSubmodule.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

def famZMod_3 (P : Space n → ℂ) (y : Space n) : ℂ := (submoduleInProof_277 y : ℂ) * cexp (1 / 2 * P y)

theorem famZModIdentity_3 (P : Space n → ℂ) {y : Space n} (hy : 1 / 4 < detIdentity y) :
    famZMod_3 P =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {z : Space n | 1 / 4 < detIdentity z} := isOpen_lt continuous_const (contDiffGt (n := n)).continuous
  filter_upwards [ho.mem_nhds hy] with z hz
  simp [famZMod_3, submoduleEqZero_16 hz.le]

theorem yMemBall {y : Space n} (hy : detIdentity y < 1) : y ∈ ball (0 : Space n) 1 := by
  rw [mem_ball_zero_iff]
  nlinarith [normLeDetIdentity y, norm_nonneg y]

theorem contDiffFamZMod {P : Space n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) : ContDiff ℝ ∞ (famZMod_3 P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : detIdentity y < 1
  · have hAlgebraicNumbersDivisibility : ContDiffAt ℝ ∞ P y := hP.contDiffAt (isOpen_ball.mem_nhds (yMemBall hy))
    exact (ofRealCLM.contDiff.comp contDiffSubmodule).contDiffAt.mul
      ((contDiffAt_const.mul hAlgebraicNumbersDivisibility).cexp)
  · exact contDiffAt_const.congr_of_eventuallyEq (famZModIdentity_3 P (by linarith))

theorem normLeOneInProof_8 (j : Fin n) : ‖tendstoGtAtTop_3 j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [tendstoGtAtTop_3]
  · simp [tendstoGtAtTop_3, h]

theorem cexpEqExp_26 (z : ℂ) : ‖cexp (1 / 2 * z)‖ ^ 2 = Real.exp z.re := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp
  ring

theorem fderivLeCexp {P : Space n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) {y : Space n}
    (hy : y ∈ ball (0 : Space n) 1) (u : Space n) :
    ‖fderivInProof_2 (famZMod_3 P) y u‖ ≤ ‖cexp (1 / 2 * P y)‖ * (‖fderivInProof_2 P y u‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖ * ‖u‖) := by
  have hNatDegreeLeN : HasFDerivAt P (fderiv ℝ P y) y :=
    ((hP.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hχ : HasFDerivAt (fun z => (submoduleInProof_277 z : ℂ)) (ofRealCLM.comp (fderiv ℝ submoduleInProof_277 y)) y :=
    ofRealCLM.hasFDerivAt.comp y ((contDiffSubmodule.differentiable (by simp)) y).hasFDerivAt
  have hE := (hNatDegreeLeN.const_mul (1 / 2 : ℂ)).cexp
  have hg : HasFDerivAt (fun z => (submoduleInProof_277 z : ℂ) * cexp (1 / 2 * P z)) _ y := hχ.mul hE
  set D := fderiv ℝ submoduleInProof_277 y
  have key : fderivInProof_2 (famZMod_3 P) y u = cexp (1 / 2 * P y) * ((submoduleInProof_277 y : ℂ) / 2 * fderivInProof_2 P y u +
      (((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2) := by
    unfold fderivInProof_2
    rw [show famZMod_3 P = fun z => (submoduleInProof_277 z : ℂ) * cexp (1 / 2 * P z) from rfl, hg.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, smul_eq_mul]
    ring
  rw [key, norm_mul]
  gcongr
  have h1 : ‖(submoduleInProof_277 y : ℂ) / 2 * fderivInProof_2 P y u‖ ≤ ‖fderivInProof_2 P y u‖ / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (submoduleNonneg_5 y).1]
    have := (submoduleNonneg_5 y).2
    have := norm_nonneg (fderivInProof_2 P y u)
    simp only [RCLike.norm_ofNat]
    nlinarith
  have ha : ‖((D u : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]; exact D.le_opNorm u
  have hb : ‖((D (I • u) : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]
    calc ‖D (I • u)‖ ≤ ‖D‖ * ‖I • u‖ := D.le_opNorm _
      _ = ‖D‖ * ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖(((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2‖ ≤ ‖D‖ * ‖u‖ := by
    rw [norm_div]
    simp only [RCLike.norm_ofNat]
    have := norm_add_le ((D u : ℝ) : ℂ) (I * ((D (I • u) : ℝ) : ℂ))
    rw [norm_mul, Complex.norm_I, one_mul] at this
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem famZModIdentity_2 {P : Space n → ℂ} {v : Space n → ℝ} {c K : ℝ} (hP : ContDiffOn ℝ ∞ P (ball 0 1))
    (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (submoduleInProof_277 : Space n → ℝ) y‖ ≤ K)
    (hPv : ∀ y ∈ ball (0 : Space n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧ ∀ u, ‖fderivInProof_2 P y u‖ ≤ c * ‖y‖ * ‖u‖) :
    (∀ y j, ‖fderivInProof_2 (famZMod_3 P) y (tendstoGtAtTop_3 j)‖ ^ 2 * Real.exp (-v y) ≤ detIdentity_41 (Real.exp c * (c / 2 + K) ^ 2) y) ∧
    (∀ y, ‖famZMod_3 P y‖ ^ 2 * Real.exp (-v y) ≤ Real.exp c) ∧ (∀ y, 1 / 4 ≤ detIdentity y → famZMod_3 P y = 0) ∧
    ‖famZMod_3 P 0‖ ^ 2 * Real.exp (-v 0) = 1 := by
  have hE : ∀ y ∈ ball (0 : Space n) 1, ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) ≤ Real.exp (c * ‖y‖ ^ 2) := by
    intro y hy
    rw [cexpEqExp_26, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hPv y hy).1).2])
  have hy1 : ∀ y ∈ ball (0 : Space n) 1, ‖y‖ ^ 2 ≤ 1 := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  refine ⟨fun y j => ?_, fun y => ?_, fun y hy => by simp [famZMod_3, submoduleEqZero_16 hy], ?_⟩
  · by_cases h1 : detIdentity y < 1
    · have hy := yMemBall h1
      have hd := fderivLeCexp hP hy (tendstoGtAtTop_3 j)
      have hdP := (hPv y hy).2 (tendstoGtAtTop_3 j)
      have hax := normLeOneInProof_8 j
      have hny := norm_nonneg y
      have hDj : ‖fderivInProof_2 P y (tendstoGtAtTop_3 j)‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖ * ‖tendstoGtAtTop_3 j‖ ≤ c * ‖y‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖ := by
        have := norm_nonneg (fderiv ℝ (submoduleInProof_277 : Space n → ℝ) y)
        have : c * ‖y‖ * ‖tendstoGtAtTop_3 j‖ ≤ c * ‖y‖ := mul_le_of_le_one_right (by positivity) hax
        nlinarith [norm_nonneg (tendstoGtAtTop_3 j)]
      have hsq : ‖fderivInProof_2 (famZMod_3 P) y (tendstoGtAtTop_3 j)‖ ^ 2 ≤
          ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (mul_le_mul_of_nonneg_left hDj (norm_nonneg _))) 2
      have hexpImpl : Real.exp (c * ‖y‖ ^ 2) ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
      have hmainImpl : ‖fderivInProof_2 (famZMod_3 P) y (tendstoGtAtTop_3 j)‖ ^ 2 * Real.exp (-v y) ≤
          Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖) ^ 2 := by
        calc ‖fderivInProof_2 (famZMod_3 P) y (tendstoGtAtTop_3 j)‖ ^ 2 * Real.exp (-v y)
            ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖) ^ 2 * Real.exp (-v y) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = (‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y)) * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖) ^ 2 := by ring
          _ ≤ Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖) ^ 2 :=
              mul_le_mul_of_nonneg_right ((hE y hy).trans hexpImpl) (sq_nonneg _)
      by_cases h2 : detIdentity y < 1 / 16
      · simp only [detIdentity_41, h2, ↓reduceIte]
        rw [fderivEqZero_34 h2, norm_zero, add_zero] at hmainImpl
        refine hmainImpl.trans ?_
        have hn := normLeDetIdentity y
        have : (c * ‖y‖ / 2) ^ 2 ≤ (c / 2 + K) ^ 2 * detIdentity y := by
          have : (c * ‖y‖ / 2) ^ 2 = (c / 2) ^ 2 * ‖y‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hn (by positivity) (by positivity)
        calc Real.exp c * (c * ‖y‖ / 2) ^ 2 ≤ Real.exp c * ((c / 2 + K) ^ 2 * detIdentity y) := by gcongr
          _ = Real.exp c * (c / 2 + K) ^ 2 * detIdentity y := by ring
      · simp only [detIdentity_41, h2, h1, ↓reduceIte]
        refine hmainImpl.trans ?_
        have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
        have : c * ‖y‖ / 2 + ‖fderiv ℝ submoduleInProof_277 y‖ ≤ c / 2 + K := by
          have := hK y
          nlinarith
        gcongr
    · have h2 : ¬ detIdentity y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
      have hz : fderiv ℝ (famZMod_3 P) y = 0 := by
        rw [(famZModIdentity_3 P (by linarith : (1 : ℝ) / 4 < detIdentity y)).fderiv_eq, fderiv_const_apply]
      simp only [detIdentity_41, h1, h2, ↓reduceIte, fderivInProof_2, hz]
      simp
  · by_cases h1 : detIdentity y < 1
    · have hy := yMemBall h1
      have : ‖famZMod_3 P y‖ ^ 2 ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 := by
        rw [famZMod_3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (submoduleNonneg_5 y).1]
        have := (submoduleNonneg_5 y)
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      calc ‖famZMod_3 P y‖ ^ 2 * Real.exp (-v y) ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ Real.exp (c * ‖y‖ ^ 2) := hE y hy
        _ ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
    · rw [show famZMod_3 P y = 0 by simp [famZMod_3, submoduleEqZero_16 (by linarith : (1 : ℝ) / 4 ≤ detIdentity y)]]
      simp [Real.exp_nonneg]
  · have h0 : detIdentity (0 : Space n) = 0 := by simp [detIdentity]
    have hc0 := submoduleEqOne_4 (n := n) (y :=           0) (by rw [h0]; norm_num)
    have hreImpl : (P 0).re = v 0 := by
      have := (hPv 0 (mem_ball_self one_pos)).1
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      linarith [abs_nonneg ((P 0).re - v 0),     abs_le.1 this]
    rw [famZMod_3, hc0, Complex.ofReal_one, one_mul, cexpEqExp_26, hreImpl, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.OneOfOneLeSmoothTransitionTheory
