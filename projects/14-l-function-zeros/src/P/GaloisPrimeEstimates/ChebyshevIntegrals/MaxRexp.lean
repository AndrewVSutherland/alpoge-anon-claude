module

public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

noncomputable def maxRexp (T v : ℝ) : ℝ :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

noncomputable def maxRexp_2 (T v : ℝ) : ℝ :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem hasDerivAtGtMax_2 (z : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have hNeInProof : ∀ y ≠ (0 : ℝ), HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max y 0 ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have logHeightLeFinrank : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        simp [max_eq_right hz.le]
      rw [max_eq_right h.le]
      simpa using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq logHeightLeFinrank
    · have logHeightLeFinrank : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun z => z ^ 3 := by
        filter_upwards [eventually_gt_nhds h] with z hz
        simp [max_eq_left hz.le]
      rw [max_eq_left h.le]
      convert (hasDerivAt_pow 3 y).congr_of_eventuallyEq logHeightLeFinrank using 1
  rcases eq_or_ne z 0 with rfl | hz
  · exact hasDerivAt_of_hasDerivAt_of_ne hNeInProof (by fun_prop) (by fun_prop)
  · exact hNeInProof z hz

theorem hasDerivAtMaxRexp (T v : ℝ) : HasDerivAt (maxRexp T) (maxRexp_2 T v) v := by
  have hinImpl : HasDerivAt (fun v => 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((hasDerivAtGtMax_2 _).comp v hinImpl).const_mul 4 using 1
  · ext w
    simp [maxRexp, Function.comp]
  · simp only [maxRexp_2]
    ring

theorem continuousMaxRexp (T : ℝ) : Continuous (maxRexp T) := by
  unfold maxRexp
  fun_prop

theorem continuousMaxRexp_2 (T : ℝ) : Continuous (maxRexp_2 T) := by
  unfold maxRexp_2
  fun_prop

theorem maxRexpEqZero {T v : ℝ} (h : v ≤ T) : maxRexp T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [maxRexp, max_eq_right h1]

theorem maxRexpEqZero_2 {T v : ℝ} (h : v ≤ T) : maxRexp_2 T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [maxRexp_2, max_eq_right h1]

theorem maxNonneg_14 (T v : ℝ) :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [Real.exp_pos (T - v)]) zero_le_one⟩

theorem maxRexpNonneg_3 (T v : ℝ) : 0 ≤ maxRexp T v ∧ maxRexp T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := maxNonneg_14 T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold maxRexp; positivity, by unfold maxRexp; linarith⟩

theorem maxRexpNonneg_2 (T v : ℝ) :
    0 ≤ maxRexp_2 T v ∧ maxRexp_2 T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := maxNonneg_14 T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := Real.exp_pos (T - v)
  refine ⟨by unfold maxRexp_2; positivity, ?_⟩
  unfold maxRexp_2
  nlinarith

theorem maxRexpNonneg {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ maxRexp t v - maxRexp t' v ∧ maxRexp t v - maxRexp t' v ≤ 12 * rexp (t' - v) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := Real.exp_le_exp.2 (by linarith)
  have hα : 0 < α := Real.exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0Impl : 0 ≤ b := le_max_right _ _
  have ha1Impl : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have : b = 1 - β := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have : b = 0 := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have toIntegerInProof : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  have hmono : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb0Impl hba 3
  simp only [maxRexp]
  constructor <;> nlinarith

theorem maxRexpIdentity (T u : ℝ) : maxRexp T (u + T) = maxRexp 0 u := by
  simp only [maxRexp]
  ring_nf

theorem maxRexpIdentity_2 (T u : ℝ) : maxRexp_2 T (u + T) = maxRexp_2 0 u := by
  simp only [maxRexp_2]
  ring_nf

end ZeroFreeHalfPlane
