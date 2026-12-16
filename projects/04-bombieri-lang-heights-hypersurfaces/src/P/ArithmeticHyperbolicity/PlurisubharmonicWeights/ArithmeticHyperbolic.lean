import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.BddAboveRangeOfHasCompactSupportTheory

variable {n : ℕ}

def arithmeticHyperbolic_12 (ρ : Space n → ℝ) (s : ℝ) (y x : Space n) : ℝ := (s ^ (2 * n))⁻¹ * ρ (s⁻¹ • (x - y))

def arithmeticHyperbolic_10 (ρ : Space n → ℝ) (s : ℝ) (f : Space n → ℂ) (y : Space n) : ℂ :=
  ∫ x, arithmeticHyperbolic_12 ρ s y x • f x

theorem valueNonneg_218 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) (s : ℝ) (y x : Space n) :
    0 ≤ arithmeticHyperbolic_12 ρ s y x :=
  mul_nonneg (inv_nonneg.2 ((even_two_mul n).pow_nonneg s)) (hρ.2.1 _)

theorem valueEqZero_416 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {s : ℝ} (hs : 0 < s) {y x : Space n}
    (h : s ≤ dist x y) : arithmeticHyperbolic_12 ρ s y x = 0 := by
  by_contra hNeInProof
  have h0 : ρ (s⁻¹ • (x - y)) ≠ 0 := fun h0 => hNeInProof (by simp [arithmeticHyperbolic_12, h0])
  have hm := hρ.2.2.1 (subset_tsupport _ h0)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs] at hm
  rw [dist_eq_norm] at h
  have := (inv_mul_lt_iff₀ hs).1 hm
  linarith

theorem negOneSmulSmulNegEq {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) (s : ℝ) (y x : Space n) :
    arithmeticHyperbolic_12 ρ s y x = arithmeticHyperbolic_12 ρ s x y := by
  have h := hρ.2.2.2.2 (-1) (s⁻¹ • (x - y)) (by simp)
  rw [neg_one_smul, ← smul_neg, neg_sub] at h
  simp [arithmeticHyperbolic_12, h]

theorem continuousGt_11 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) (s : ℝ) :
    Continuous fun p : Space n × Space n => arithmeticHyperbolic_12 ρ s p.1 p.2 :=
  continuous_const.mul (hρ.1.continuous.comp
    ((continuous_snd.sub continuous_fst).const_smul s⁻¹))

theorem cBound_18 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) (s : ℝ) :
    ∃ C, ∀ y x, arithmeticHyperbolic_12 ρ s y x ≤ C := by
  have hcs : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hρ.1.continuous.bddAbove_range_of_hasCompactSupport hcs
  refine ⟨(s ^ (2 * n))⁻¹ * C, fun y x => ?_⟩
  exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (inv_nonneg.2 ((even_two_mul n).pow_nonneg s))

theorem integralIdentity_39 {ρ : Space n → ℝ} {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space n → E) (y : Space n) :
    ∫ x, arithmeticHyperbolic_12 ρ s y x • f x = ∫ ζ, ρ ζ • f (y + s • ζ) := by
  set G : Space n → E := fun w => arithmeticHyperbolic_12 ρ s y (y + w) • f (y + w) with hG
  have hfin : Module.finrank ℝ (Space n) = 2 * n := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]; simp [mul_comm]
  have hpowImpl : 0 < s ^ (2 * n) := pow_pos hs _
  have key : ∀ ζ : Space n, ρ ζ • f (y + s • ζ) = (s ^ (2 * n)) • G (s • ζ) := by
    intro ζ
    simp only [hG, arithmeticHyperbolic_12, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hpowImpl.ne', one_mul]
  have h1 : ∫ x, arithmeticHyperbolic_12 ρ s y x • f x = ∫ w, G w := (integral_add_left_eq_self _ y).symm
  rw [h1, integral_congr_ae (Eventually.of_forall key), integral_smul,
    Measure.integral_comp_smul, hfin, smul_smul, abs_of_pos (inv_pos.2 hpowImpl), mul_inv_cancel₀ hpowImpl.ne',
    one_smul]

theorem integralEqOne_2 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {s : ℝ} (hs : 0 < s) (y : Space n) :
    ∫ x, arithmeticHyperbolic_12 ρ s y x = 1 := by
  have := integralIdentity_39 (ρ := ρ) hs (fun _ => (1 : ℝ)) y
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hρ.2.2.2.1]

theorem integralIdentity_40 {ρ : Space n → ℝ} (s t : ℝ) (y x : Space n) :
    ∫ z, arithmeticHyperbolic_12 ρ t y z * arithmeticHyperbolic_12 ρ s z x = ∫ z, arithmeticHyperbolic_12 ρ s y z * arithmeticHyperbolic_12 ρ t z x := by
  rw [← integral_sub_left_eq_self _ volume (y + x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e1 : y + x - z - y = x - z := by abel
  have e2 : x - (y + x - z) = z - y := by abel
  simp only [arithmeticHyperbolic_12, e1, e2]
  ring

end Arithmetic.Hyperbolic.BddAboveRangeOfHasCompactSupportTheory
