module
public import P.EffectiveVojtaInequality.SumProductEstimates.BGtPrimePrimeSetoidData
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppIdentityRefin
public import P.EffectiveVojtaInequality.SumProductEstimates.Hmono
public import P.EffectiveVojtaInequality.SumProductEstimates.SumNonneg

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real

private lemma expBound_178 (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ε ^ 2 * Real.exp (-22 / ε) / 100 * (1 - Real.log (ε ^ 2 * Real.exp (-22 / ε) / 100)) +
        ε ^ 2 * Real.exp (-22 / ε) / 100 * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) := by
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have hexpImpl : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have hLtOfLtOfLeIdentity_5 : 0 < κ := by positivity
  have hLogIdentity_87 : Real.log κ = 2 * Real.log ε + -22 / ε - Real.log 100 := by
    rw [hκ, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) hexpImpl.ne',
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hLogIdentity_71 : 1 - ε⁻¹ ≤ Real.log ε := Real.one_sub_inv_le_log_of_pos hε
  have hmarkedImpl : Real.log 100 ≤ 7 * Real.log 2 := by
    have h7 : (7 : ℝ) * Real.log 2 = Real.log (2 ^ 7) := by
      rw [Real.log_pow]
      norm_num
    rw [h7]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hSubMemPow
  have hbound : 1 - Real.log κ + Real.log 2 ≤ 31 * ε⁻¹ := by
    rw [hLogIdentity_87]
    have : (-22 : ℝ) / ε = -22 * ε⁻¹ := by ring
    rw [this]
    nlinarith
  have hmono : Real.exp (-22 / ε) ≤ Real.exp (-21 / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hε.le)
  have heq : κ * (31 * ε⁻¹) = 31 / 100 * ε * Real.exp (-22 / ε) := by
    rw [hκ]
    field_simp
  calc κ * (1 - Real.log κ) + κ * Real.log 2 = κ * (1 - Real.log κ + Real.log 2) := by ring
    _ ≤ κ * (31 * ε⁻¹) := mul_le_mul_of_nonneg_left hbound hLtOfLtOfLeIdentity_5.le
    _ = 31 / 100 * ε * Real.exp (-22 / ε) := heq
    _ ≤ ε / 2 * Real.exp (-21 / ε) := by nlinarith [Real.exp_pos (-21 / ε)]

theorem expInProof_141 (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    MatrixCondition_30 ε (ε ^ 2 * Real.exp (-22 / ε) / 100) := by
  have argumentInProof_2 : MatrixExpCondition_5 := hmonoInProof suppIdentityRefin
  have cardCondition_62 : MatrixCondition_54 := sumNonneg_2 suppIdentityRefin
  unfold MatrixCondition_30
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have hexpImpl : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have hWithZeroIdentity : Real.exp (-22 / ε) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 22 / ε := by positivity
    rw [neg_div]
    linarith)
  have hLtOfLtOfLeIdentity_5 : 0 < κ := by positivity
  have hPowEqBy_598 : κ ≤ ε ^ 2 / 100 := by
    rw [hκ]
    nlinarith [sq_nonneg ε]
  have hLe_107 : κ ≤ 1 / 4 := by nlinarith
  have hNNRealEqBy : Real.sqrt κ ≤ ε / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hElimIdentity_3
  by_cases hH : μ₁.suppInProof x al + μ₂.suppInProof y be < Real.exp (-21 / ε)
  · exact argumentInProof_2 ε hε hSubMemPow μ₁ μ₂ x al y be W h₁ h₂ hW hH
  · push Not at hH
    have hL := cardCondition_62 κ hLtOfLtOfLeIdentity_5 hLe_107 μ₁ μ₂ x al y be W h₁ h₂ hW hElimIdentity_3
    have hT : κ * (1 - Real.log κ) + κ * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) :=
      expBound_178 ε hε hSubMemPow
    have realInProof_46 : 0 ≤ μ₁.suppInProof x al + μ₂.suppInProof y be := le_trans (Real.exp_pos _).le hH
    have hS : Real.sqrt κ * (μ₁.suppInProof x al + μ₂.suppInProof y be) ≤
        ε / 2 * (μ₁.suppInProof x al + μ₂.suppInProof y be) :=
      mul_le_mul_of_nonneg_right hNNRealEqBy realInProof_46
    have hE : ε / 2 * Real.exp (-21 / ε) ≤ ε / 2 * (μ₁.suppInProof x al + μ₂.suppInProof y be) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    linarith


theorem matrixCondition_79 {ε κ κ' : ℝ} (h : MatrixCondition_30 ε κ) (hκ : κ' ≤ κ) : MatrixCondition_30 ε κ' := by
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hElimIdentity_3
  exact h μ₁ μ₂ x al y be W h₁ h₂ hW (hElimIdentity_3.trans hκ)

theorem powLeExp_33 (s : ℕ) (ε : ℝ) (hSubMemPow : ε ≤ 1) (hPowStrictBound_2 : 1 ≤ ε * s) :
    1 / (2 : ℝ) ^ (50 * s) ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  have hl2Impl := Real.log_two_gt_d9
  have hexpImpl : 1 / (2 : ℝ) ^ (32 * s) ≤ Real.exp (-22 / ε) := by
    have e : (1 : ℝ) / 2 ^ (32 * s) = Real.exp (-(((32 * s : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [e, Real.exp_le_exp]
    have h1 : 1 / ε ≤ s := by rw [div_le_iff₀ hε0]; linarith
    have h2 : -22 / ε = -22 * (1 / ε) := by ring
    rw [h2]
    push_cast
    nlinarith
  have hnatImpl : 100 * s ^ 2 ≤ 2 ^ (18 * s) := by
    have h1 : s ^ 2 ≤ 2 ^ (2 * s) := by
      rw [pow_mul', pow_two, pow_two]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    have hExp : 1 ≤ s := by exact_mod_cast hs1
    calc 100 * s ^ 2 ≤ 2 ^ 7 * 2 ^ (2 * s) := Nat.mul_le_mul (by norm_num) h1
      _ = 2 ^ (7 + 2 * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (18 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRealEqTrue : 100 * (s : ℝ) ^ 2 ≤ 2 ^ (18 * s) := by exact_mod_cast hnatImpl
  have hsq : 1 / (s : ℝ) ^ 2 ≤ ε ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  calc 1 / (2 : ℝ) ^ (50 * s) = 1 / (2 ^ (18 * s) * 2 ^ (32 * s)) := by
        rw [← pow_add]; ring_nf
    _ ≤ 1 / (100 * (s : ℝ) ^ 2 * 2 ^ (32 * s)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hRealEqTrue (by positivity))
    _ = 1 / (s : ℝ) ^ 2 * (1 / 2 ^ (32 * s)) / 100 := by field_simp
    _ ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by gcongr

theorem castNonnegLtOrGe_2 : MatrixConditionCondition_25 := by
  intro s ε hSubMemPow hPowStrictBound_2
  have hε0 : 0 < ε := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  exact @matrixCondition_79 ε _ _ (expInProof_141 ε hε0 hSubMemPow) (powLeExp_33 s ε hSubMemPow hPowStrictBound_2)

end Corollaries.SumProduct.ExplicitConstantsForm
