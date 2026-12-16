module
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem UltrafilterTendstoAtTopRepData.valueNonneg_42 (sc : UltrafilterTendstoAtTopRepData) : 0 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.expLeAdd
    rw [h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h2 := (sc.existsComputableEffectiveCase P hP).2
  have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

namespace PrimesSubmoduleZModTopData

theorem SignIdentityWittVectorCondition.mono {L : PrimesSubmoduleZModTopData} {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} {t : TowerConstantsImpl g Lp}
    {G₀ e₀ ε₀ : ℝ} (h : L.SignIdentityWittVectorCondition c' sc g t G₀ e₀ ε₀) : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀ := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hpowImpl : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ coefficientNormInProof hcc
  obtain ⟨⟨he, hτ⟩, hK, hexpImpl, hβ, hlo, hΛ, hfl, consValFinOne, hY⟩ := h.logBound
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have logInProof_149 : 1 ≤ g.β * sc.T := by nlinarith
  have hPrimeFactorsIdentity : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ logInProof_149 hcc
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) hpowImpl
  refine { h with
    logBound := ⟨⟨le_trans he hinv, hτ⟩, hK, hexpImpl, le_trans hpowImpl hβ, le_trans hPrimeFactorsIdentity hlo, le_trans hPrimeFactorsIdentity hΛ, hfl,
      ?_, hY⟩
    hCardBound_2 := le_trans hpowImpl h.hCardBound_2
    hPowBound_12 := le_trans (mul_le_mul_of_nonneg_left hPrimeFactorsIdentity (pow_nonneg sc.valueNonneg_42 _)) h.hPowBound_12 }
  intro P hP
  obtain ⟨h1, h2⟩ := consValFinOne P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
