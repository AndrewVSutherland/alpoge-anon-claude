module
public import P.GaloisPrimeEstimates.ExponentialGrids.IcoLeExp
public import P.GaloisPrimeEstimates.ExponentialGrids.IndicatorIdentityEqRefl
public import P.GaloisPrimeEstimates.ExponentialGrids.ExpBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace IccIndicatorApplyTheory

variable {e : ℝ → ℝ} {h₀ β' : ℝ}

theorem mulLeAdd_13 (hh : 0 < h₀) : (icc_2 (1 / 20) h₀ : ℝ) * h₀ ≤ 1 / 20 + h₀ := by
  have h1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hh.le)
  have h2 := mul_lt_mul_of_pos_right h1 hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  unfold icc_2
  linarith

theorem logMemIcc (he : ContDiffTsupportCondition (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (j₁ j₂ : ℤ)
    (μ : ℝ) : logInProof_12 e (1 / 20) h₀ β' j₁ j₂ μ ∈ Set.Icc 0 1 := by
  unfold logInProof_12
  split_ifs
  · exact iccMembership he (by norm_num) (by norm_num) hh (by linarith) _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem logIffExp_3 (he : ContDiffTsupportCondition (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hMatrixBound : j₂ + icc_2 (1 / 20) h₀ < j₃ - icc_2 (1 / 20) h₀) {A α : ℕ}
    (hα : α < A) :
    ∃ p q : ℤ, j₂ - icc_2 (1 / 20) h₀ ≤ p ∧ p ≤ j₂ + icc_2 (1 / 20) h₀ ∧
      j₃ - icc_2 (1 / 20) h₀ ≤ q ∧ q ≤ j₃ + icc_2 (1 / 20) h₀ ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * logInProof_12 e (1 / 20) h₀ β' j₂ j₃ μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀)) := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hα)
  have hh2Impl : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := loBound (F := icoExp e (1 / 20) h₀ j₂ j₃)
    (lo := j₂ - icc_2 (1 / 20) h₀) (b := j₂ + icc_2 (1 / 20) h₀)
    (c := j₃ - icc_2 (1 / 20) h₀) (hi := j₃ + icc_2 (1 / 20) h₀) hMatrixBound (by omega)
    (fun t ht => valueEqZero_143 he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t ht => valueEqZero_143 he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t ht1Impl ht2Impl => oneIdentity_92 he (by norm_num) (by norm_num) hh hh2Impl (Set.mem_Ico.2 ⟨ht1Impl, ht2Impl⟩))
    (monotoneOnIic he (by norm_num) (by norm_num) hh j₂ j₃)
    (antitoneOnIci he (by norm_num) (by norm_num) hh j₂ j₃)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast hα)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hμ => ?_⟩
  rw [logInProof_12, if_pos hμ, ← logIffExp hβ' hh hμ p, ← logIffExp_2 hβ' hh hμ q, ← h5,
    div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

theorem mapRingHomGt (he : ContDiffTsupportCondition (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    (j₂ j₃ : ℤ) {μ : ℝ} (hμ : 0 < μ) (h0 : 0 < logInProof_12 e (1 / 20) h₀ β' j₂ j₃ μ)
    (h1 : logInProof_12 e (1 / 20) h₀ β' j₂ j₃ μ < 1) :
    (β' * Real.exp (((j₂ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₂ + icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₃ + icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
  have hh2Impl : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [logInProof_12, if_pos hμ] at h0 h1
  rw [← logIffExp hβ' hh hμ, ← logIffExp_2 hβ' hh hμ, ← logIffExp hβ' hh hμ,
    ← logIffExp_2 hβ' hh hμ]
  set t := ⌊Real.log (μ / β') / h₀⌋
  by_cases ha : t < j₂ - icc_2 (1 / 20) h₀ ∨ j₃ + icc_2 (1 / 20) h₀ ≤ t
  · exfalso
    have := valueEqZero_143 he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃) (t := t)
      (fun hm => by rw [Set.mem_Ico] at hm; omega)
    linarith
  · by_cases hb : j₂ + icc_2 (1 / 20) h₀ ≤ t ∧ t < j₃ - icc_2 (1 / 20) h₀
    · exfalso
      have := oneIdentity_92 he (by norm_num) (by norm_num) hh hh2Impl (Set.mem_Ico.2 hb)
      linarith
    · omega

theorem expStrictBound_4 (he : ContDiffTsupportCondition (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ j₃ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < logInProof_12 e (1 / 20) h₀ β' j₂ j₃ μ) :
    μ < β' * Real.exp (((j₃ + icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by
  rw [logInProof_12, if_pos hμ] at h0
  rw [← logIffExp_2 hβ' hh hμ]
  by_contra hc
  push Not at hc
  have := valueEqZero_143 he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃)
    (t := ⌊Real.log (μ / β') / h₀⌋) (fun hm => by rw [Set.mem_Ico] at hm; omega)
  linarith

theorem logIdentity_22 (he : ContDiffTsupportCondition (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hj₂ : 0 ≤ j₂) (hj₂₃ : j₂ ≤ j₃) {μ : ℝ} (hμ : 0 < μ)
    (hlo : β' * Real.exp (((icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ)
    (hhi : μ < β' * Real.exp (((j₃ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) :
    logInProof_12 e (1 / 20) h₀ β' 0 j₂ μ = 1 - logInProof_12 e (1 / 20) h₀ β' j₂ j₃ μ := by
  have hh2Impl : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [← logIffExp hβ' hh hμ] at hlo
  rw [← logIffExp_2 hβ' hh hμ] at hhi
  rw [logInProof_12, logInProof_12, if_pos hμ, if_pos hμ]
  have haddImpl := addIdentity_340 (e := e) (η := 1 / 20) (h := h₀) hj₂ hj₂₃ ⌊Real.log (μ / β') / h₀⌋
  rw [oneIdentity_92 he (by norm_num) (by norm_num) hh hh2Impl (j₁ := 0) (j₂ := j₃)
    (Set.mem_Ico.2 ⟨by omega, by omega⟩)] at haddImpl
  linarith

theorem logEqZero_6 (he : ContDiffTsupportCondition (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (hhi : β' * Real.exp (((j₂ + icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ) :
    logInProof_12 e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  rw [← logIffExp hβ' hh hμ] at hhi
  rw [logInProof_12, if_pos hμ]
  exact valueEqZero_143 he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)

theorem logEqZero_7 (he : ContDiffTsupportCondition (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hlo : μ < β' * Real.exp (((-(icc_2 (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀)) :
    logInProof_12 e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  unfold logInProof_12
  split_ifs with hμ
  · rw [← logIffExp_2 hβ' hh hμ] at hlo
    exact valueEqZero_143 he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)
  · rfl

end IccIndicatorApplyTheory
end ZeroFreeHalfPlane
