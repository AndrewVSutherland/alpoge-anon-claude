module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma prodLeExp_3 {q : ℂ} (hq : ‖q‖ < 1) :
    ‖∏' n : ℕ, (1 - q ^ (n + 1)) - 1‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) - 1 := by
  have hq0Impl : 0 ≤ ‖q‖ := norm_nonneg q
  have hsum : HasSum (fun n : ℕ ↦ ‖q‖ ^ (n + 1)) (‖q‖ / (1 - ‖q‖)) := by
    have := (hasSum_geometric_of_lt_one hq0Impl hq).mul_left ‖q‖
    simpa [pow_succ', div_eq_mul_inv] using this
  have hP := (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  refine le_of_tendsto ((hP.sub_const 1).norm) (Eventually.of_forall fun N ↦ ?_)
  have h1 := Finset.norm_prod_one_add_sub_one_le (Finset.range N) (fun i ↦ -q ^ (i + 1))
  simp only [norm_neg, norm_pow, ← sub_eq_add_neg] at h1
  refine h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  exact sum_le_hasSum (Finset.range N) (fun i _ ↦ by positivity) hsum

private lemma periodicEqExp (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * π * τ.im) ∧
      Real.exp (-2 * π * τ.im) ≤ 1 / 20 := by
  refine ⟨by simp [Function.Periodic.qParam, Complex.norm_exp], ?_⟩
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have he := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 1]
  have hle : -2 * π * τ.im ≤ -3 := by nlinarith [Real.pi_gt_three]
  have : Real.exp (-2 * π * τ.im) * Real.exp 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp := Real.exp_pos (-2 * π * τ.im)
  nlinarith

private lemma modularFormEqExp (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ∃ P : ℂ, ‖ModularForm.discriminant τ‖ = Real.exp (-2 * π * τ.im) * ‖P‖ ^ 24 ∧
      ‖P - 1‖ ≤ 1 / 18 := by
  obtain ⟨hqnImpl, hInlDistinct_2⟩ := periodicEqExp τ hτ
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hq
  have hq1Impl : ‖q‖ < 1 := by rw [hqnImpl]; linarith
  refine ⟨∏' n : ℕ, (1 - q ^ (n + 1)), ?_, ?_⟩
  · rw [ModularForm.discriminant_eq_q_prod, norm_mul, hqnImpl, ← norm_pow]
    congr 2
    exact (ModularForm.multipliable_one_sub_pow hq1Impl).tprod_pow 24
  · refine (prodLeExp_3 hq1Impl).trans ?_
    have hs : ‖q‖ / (1 - ‖q‖) ≤ 1 / 19 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have he : Real.exp (1 / 19) ≤ 19 / 18 := by
      have h := Real.one_sub_le_exp_neg (1 / 19)
      have hp := Real.exp_pos (1 / 19)
      have hm : Real.exp (1 / 19) * Real.exp (-(1 / 19)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    linarith [Real.exp_le_exp.mpr hs]

theorem modularFormLeExp (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖ModularForm.discriminant τ‖ ≤ 4 * Real.exp (-2 * π * τ.im) := by
  obtain ⟨P, hΔ, hP⟩ := modularFormEqExp τ hτ
  have hSumMemRange : ‖P‖ ≤ 19 / 18 := by
    have := norm_le_norm_sub_add P 1
    rw [norm_one] at this
    linarith
  have zModCastHom_3 : ‖P‖ ^ 24 ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg P) hSumMemRange 24).trans (by norm_num)
  rw [hΔ, mul_comm 4]
  exact mul_le_mul_of_nonneg_left zModCastHom_3 (Real.exp_pos _).le

theorem expLeModularForm (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    Real.exp (-2 * π * τ.im) / 4 ≤ ‖ModularForm.discriminant τ‖ := by
  obtain ⟨P, hΔ, hP⟩ := modularFormEqExp τ hτ
  have hSumMemRange : 17 / 18 ≤ ‖P‖ := by
    have := norm_sub_norm_le (1 : ℂ) P
    rw [norm_one, norm_sub_rev] at this
    linarith
  have zModCastHom_3 : (1 : ℝ) / 4 ≤ ‖P‖ ^ 24 :=
    (by norm_num : (1 : ℝ) / 4 ≤ (17 / 18) ^ 24).trans
      (pow_le_pow_left₀ (by norm_num) hSumMemRange 24)
  rw [hΔ, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left zModCastHom_3 (Real.exp_pos _).le

end Corollaries
