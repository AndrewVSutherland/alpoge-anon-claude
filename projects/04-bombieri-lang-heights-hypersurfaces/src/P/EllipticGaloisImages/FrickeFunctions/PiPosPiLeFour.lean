module
public import P.EllipticGaloisImages.FrickeFunctions.ExpLeModularForm
public import P.EllipticGaloisImages.FrickeFunctions.NormLeExp

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma modularGroupThreeLeFourMulImSqOfLe {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  nlinarith

private lemma expBound_195 : (108000 : ℝ) ≤ Real.exp 100 := by
  have memComplSingletonIff_7 : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have e4 : Real.exp 100 = Real.exp 25 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e4]
  calc (108000 : ℝ) ≤ 26 ^ 4 := by norm_num
    _ ≤ Real.exp 25 ^ 4 := pow_le_pow_left₀ (by norm_num) memComplSingletonIff_7 4

private lemma normEqModularForm_2 (τ : ℍ) :
    ‖modularFormDiscriminant τ‖ = ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ := by
  rw [modularFormDiscriminant, norm_div, norm_pow]

private lemma normLeExp_33 (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖modularFormDiscriminant τ‖ ≤ Real.exp (2 * π * τ.im + 100) := by
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := expLeModularForm τ hτ
  rw [hinv] at hD
  have hE := modularFormBound τ hτ
  have hMap_3 : ‖ModularForm.E₄ τ‖ ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hE 3
  have hpos : 0 < e⁻¹ / 4 := by positivity
  rw [normEqModularForm_2, Real.exp_add, ← he]
  calc ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖
      ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (e⁻¹ / 4) :=
        div_le_div_of_nonneg_left (by positivity) hpos hD
    _ ≤ 30 ^ 3 / (e⁻¹ / 4) := div_le_div_of_nonneg_right hMap_3 hpos.le
    _ = 108000 * e := by field_simp; norm_num
    _ ≤ Real.exp 100 * e := mul_le_mul_of_nonneg_right expBound_195 he0.le
    _ = e * Real.exp 100 := mul_comm _ _

private lemma expLeNorm_12 (τ : ℍ) (hτ : 2 ≤ τ.im) :
    Real.exp (2 * π * τ.im - 100) ≤ ‖modularFormDiscriminant τ‖ := by
  have hτ' : 1 / 2 ≤ τ.im := by linarith
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := modularFormLeExp τ hτ'
  rw [hinv] at hD
  have hNNRealIdentity : 0 < ‖ModularForm.discriminant τ‖ := by
    have := expLeModularForm τ hτ'
    exact lt_of_lt_of_le (by positivity) this
  have hE : 1 / 2 ≤ ‖ModularForm.E₄ τ‖ := by
    have h1 := normLeExp_7 τ hτ
    have h2 := norm_sub_norm_le (1 : ℂ) (ModularForm.E₄ τ)
    rw [norm_sub_rev] at h2
    simp only [norm_one] at h2
    linarith
  have hMap_3 : (1 / 2 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
  have hmarkedImpl : (32 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) expBound_195
  rw [normEqModularForm_2, Real.exp_sub, ← he]
  calc e / Real.exp 100 ≤ e / 32 := div_le_div_of_nonneg_left he0.le (by norm_num) hmarkedImpl
    _ = (1 / 2) ^ 3 / (4 * e⁻¹) := by field_simp; norm_num
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (4 * e⁻¹) := div_le_div_of_nonneg_right hMap_3 (by positivity)
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ :=
        div_le_div_of_nonneg_left (by positivity) hNNRealIdentity hD

theorem piPosPiLeFour : ModularGroupLogCondition := by
  intro τ hτ
  have hy := modularGroupThreeLeFourMulImSqOfLe hτ
  have hpi := Real.pi_pos
  have hPiLeFourIdentity := Real.pi_le_four
  have hnn : 0 ≤ log⁺ ‖modularFormDiscriminant τ‖ := Real.posLog_nonneg
  rw [abs_le]
  constructor
  ·
    rcases lt_or_ge τ.im 2 with h2 | h2
    · nlinarith
    · have hlowImpl := expLeNorm_12 τ h2
      have hjposImpl : 0 < ‖modularFormDiscriminant τ‖ := lt_of_lt_of_le (Real.exp_pos _) hlowImpl
      have differentiableOnEqExp : 2 * π * τ.im - 100 ≤ Real.log ‖modularFormDiscriminant τ‖ := by
        rw [← Real.log_exp (2 * π * τ.im - 100)]
        exact Real.log_le_log (Real.exp_pos _) hlowImpl
      have : Real.log ‖modularFormDiscriminant τ‖ ≤ log⁺ ‖modularFormDiscriminant τ‖ := by
        rw [Real.posLog_apply]; exact le_max_right _ _
      linarith
  ·
    have hupImpl := normLeExp_33 τ hy
    have differentiableOnEqExp : Real.log ‖modularFormDiscriminant τ‖ ≤ 2 * π * τ.im + 100 := by
      rcases (norm_nonneg (modularFormDiscriminant τ)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; nlinarith
      · rw [← Real.log_exp (2 * π * τ.im + 100)]
        exact Real.log_le_log h0 hupImpl
    have : log⁺ ‖modularFormDiscriminant τ‖ ≤ 2 * π * τ.im + 100 := by
      rw [Real.posLog_apply]
      exact max_le (by nlinarith) differentiableOnEqExp
    linarith

end Corollaries
