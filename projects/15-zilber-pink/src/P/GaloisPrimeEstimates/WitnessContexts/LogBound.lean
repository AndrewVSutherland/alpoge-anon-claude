module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

namespace UltrafilterTendstoAtTopRepData
variable (sc : UltrafilterTendstoAtTopRepData)

theorem notNonemptyIffEqEmptySumEmpty_3 : sc.ω.S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := sc.ω.expLeAdd
  rw [h, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem logLe : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.notNonemptyIffEqEmptySumEmpty_3
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
  exact h7.trans (sc.existsComputableEffectiveCase P hP).2

theorem logLe_2 : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.notNonemptyIffEqEmptySumEmpty_3
  exact (sc.existsComputableEffectiveCase P hP).1.trans (sc.existsComputableEffectiveCase P hP).2

theorem oneLeLog_8 : 1 ≤ Real.log sc.Y := by
  rw [Real.le_log_iff_exp_le (by linarith [sc.logLe])]
  have := Real.exp_one_lt_d9
  linarith [sc.logLe]

theorem logBound_47 : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hl := sc.oneLeLog_8
  nlinarith [sc.hLogLeT]

theorem logLe_3 : (sc.n : ℝ) ≤ sc.T := by
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  have hl := sc.oneLeLog_8
  nlinarith [sc.hLogLeT]

theorem powBoundInProof_91 : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have hPowEqPowLtOne := sc.logLe
  have hΛ := sc.ω.hValuePos_5
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.expLeAdd, Finset.sum_div]
    exact Finset.sum_le_sum fun P hP => sc.ω.addLeCard_3 P hP
  have h2 : sc.ω.Λ ≤ ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) := by
    rw [le_div_iff₀ hΛ, one_mul] at h1
    exact h1
  have h3 : ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * Real.log sc.Y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP => Real.log_le_log ?_ (sc.existsComputableEffectiveCase P hP).2
    exact_mod_cast (P.2.pos)
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have hc : sc.ω.S.card ≤ (Finset.range (⌊sc.Y⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) ?_ ?_
      · intro P hP
        have hle : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hle)
      · intro P _ Q _ h
        exact Subtype.val_injective h
    rw [Finset.card_range] at hc
    have : ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ) ≤ sc.Y + 1 := by
      push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ sc.Y by linarith)]
    exact (by exact_mod_cast hc : (sc.ω.S.card : ℝ) ≤ ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ)).trans this
  have h5 : Real.log sc.Y ≤ sc.Y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h6Impl : 0 ≤ Real.log sc.Y := by linarith [sc.oneLeLog_8]
  have h7 : (sc.ω.S.card : ℝ) * Real.log sc.Y ≤ (sc.Y + 1) * (sc.Y - 1) :=
    mul_le_mul h4 h5 h6Impl (by linarith)
  nlinarith

theorem logLeMul_9 : 20 * Real.log (sc.G / sc.e) ≤ 2 * sc.T := by
  have hG : 0 < sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have logSc : 0 < sc.G / sc.e := div_pos hG sc.valuePos
  have hY : 0 < sc.Y := by linarith [sc.logLe]
  have h1 : (sc.G / sc.e) ^ 20 ≤ sc.Y ^ 2 := sc.hPowBound.trans sc.powBoundInProof_91
  have h2 := Real.log_le_log (pow_pos logSc 20) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [sc.logBound_47]

theorem logBound_69 : Real.log (sc.G / sc.e) ≤ sc.T := by
  have := sc.logLeMul_9
  have hT : 0 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  linarith

end UltrafilterTendstoAtTopRepData

theorem logBound_96 {c : ℕ} (hc : 1 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : ParWidthFactorialBoundTestData c sc g) :
    Real.log g.β ≤ sc.T := by
  obtain ⟨-, hW⟩ := h
  obtain ⟨-, -, hPowBound_72, hlo, -⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hβ : (1 : ℝ) ≤ g.β := by linarith
  have logInProof_149 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right (by linarith) coefficientNormInProof
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hCStrictBound : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hBaseIdentity_4 (by omega)
  have hle : g.β ≤ sc.Y := logInProof_149.trans (hCStrictBound.trans (hlo.trans sc.logLe_2))
  exact (Real.log_le_log (by linarith) hle).trans sc.logBound_47

end ZeroFreeHalfPlane
