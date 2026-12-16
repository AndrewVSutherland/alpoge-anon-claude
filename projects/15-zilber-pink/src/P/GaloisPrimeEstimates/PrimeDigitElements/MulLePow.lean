module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

namespace PowLePowRightLeSelfPowTheory

theorem notNonemptyIffEqEmptySumEmptyLe (sc : UltrafilterTendstoAtTopRepData) : sc.lo ≤ sc.Y ∧ 7 ≤ sc.Y := by
  have hNeInProof : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hNeInProof
  obtain ⟨h1, h2⟩ := sc.existsComputableEffectiveCase P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
  exact ⟨h1.trans h2, h7.trans h2⟩

theorem logLe_3 (sc : UltrafilterTendstoAtTopRepData) : (sc.n : ℝ) ≤ sc.T := by
  have hY := (notNonemptyIffEqEmptySumEmptyLe sc).2
  have differentiableOnEqExp : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  nlinarith [sc.hLogLeT]

theorem powBoundInProof_25 {β T : ℝ} (hβ : 1 ≤ β) (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    β * T ^ m ≤ (β * T) ^ m := by
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ hβ (by omega)

theorem gcongrInProof_3 {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.ValFrameCondition Y ζ) (hζ : ζ ≤ ζ') : ω.ValFrameCondition Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (by gcongr)⟩

theorem mulLePow_34 {T : ℝ} (hT : 100 ≤ T) :
    100 * T ≤ T ^ 2 ∧ 1600 * T ≤ T ^ 3 ∧ 10 ^ 6 * T ≤ T ^ 5 ∧ 100 * T ^ 2 ≤ T ^ 20 := by
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have h2 : 100 * T ≤ T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hT h0
  have h3 : 10 ^ 4 * T ≤ T ^ 3 := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 100 by norm_num)
    nlinarith
  refine ⟨h2, by linarith, ?_, ?_⟩
  · have h4 : 100 ≤ T ^ 2 := by nlinarith
    calc 10 ^ 6 * T = 100 * (10 ^ 4 * T) := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = T ^ 5 := by ring
  · calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ h1 (by norm_num)

end PowLePowRightLeSelfPowTheory
end ZeroFreeHalfPlane
