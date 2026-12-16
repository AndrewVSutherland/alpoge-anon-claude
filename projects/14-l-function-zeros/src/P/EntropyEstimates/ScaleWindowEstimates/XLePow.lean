module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RpowNegRpowPosOfPosTheory_3

open ZeroFreeHalfPlane

theorem xLePow_33 (C : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : UltrafilterTendstoAtTopRepData) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    4 * (20 * ResidueFamilyEstimates.oneInProof sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) ≤ ResidueFamilyEstimates.oneInProof sc 6 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 2 * Θ ^ 2 →
        ResidueFamilyEstimates.oneInProof sc 5 + x * (4 * (20 * ResidueFamilyEstimates.oneInProof sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ)))) ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
  refine ⟨729 * (C + 4), fun c hc sc Θ hΘ hPowLeT => ?_⟩
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hPowLeT
  set y : ℝ := sc.T ^ ((1 : ℝ) / 729) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hT0Impl _
  have hpowImpl : ∀ k : ℕ, sc.T ^ (-((1 : ℝ) / 729 * k)) = (y ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg hT0Impl.le, hy, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
  have hPowLePowLeft : sc.T ^ (-(1 / 81 : ℝ)) = (y ^ 9)⁻¹ := by
    rw [← hpowImpl]; norm_num
  have e5 : ResidueFamilyEstimates.oneInProof sc 5 = (y ^ 3)⁻¹ := by
    rw [← hpowImpl]; unfold ResidueFamilyEstimates.oneInProof; norm_num
  have e6 : ResidueFamilyEstimates.oneInProof sc 6 = (y ^ 1)⁻¹ := by
    rw [← hpowImpl]; unfold ResidueFamilyEstimates.oneInProof; norm_num
  have hyP : Θ ^ (C + 4) ≤ y := by
    have h1 : (Θ ^ c) ^ ((1 : ℝ) / 729) ≤ y := Real.rpow_le_rpow (by positivity) hPowLeT (by norm_num)
    have h2 : (Θ ^ c) ^ ((1 : ℝ) / 729) = Θ ^ ((c : ℝ) / 729) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have h3 : Θ ^ (((C + 4 : ℕ) : ℝ)) ≤ Θ ^ ((c : ℝ) / 729) := by
      apply Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : (C + 4) * 729 ≤ c)
    rw [Real.rpow_natCast] at h3
    rw [h2] at h1
    linarith
  have hPc : 1 ≤ Θ ^ C := one_le_pow₀ hOneStrictBound_2
  have hPowEqPowPos_2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
  have hTBound_3 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
  have hy1 : Θ ^ C * Θ ^ 4 ≤ y := by rw [← pow_add]; exact hyP
  have submoduleMatrix_21 : Θ ^ 4 ≤ Θ ^ C * Θ ^ 4 := le_mul_of_one_le_left (by positivity) hPc
  have hboundInProof : Θ ^ C ≤ y := by nlinarith
  have zModCastHom_3 : 2 * Θ ^ 2 ≤ Θ ^ 4 := by nlinarith [show Θ ^ 4 = Θ ^ 2 * Θ ^ 2 by ring]
  have hxy : 2 * Θ ^ 2 ≤ y := by linarith
  have hRpowNatCast_4 : 100 ≤ y := by nlinarith
  have hPowEqPowPos_9 : y ≤ y ^ 6 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowIdentity_453 : 0 ≤ y ^ 6 := by positivity
  have hz : 0 ≤ (y ^ 9)⁻¹ := by positivity
  have a3 : (y ^ 3)⁻¹ = y ^ 6 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have a1 : (y ^ 1)⁻¹ = y ^ 8 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have hPrimrecSuccEqTotalDegree : 80 * y ^ 6 + 4 * Θ ^ C ≤ 84 * y ^ 6 := by linarith
  have hPowEqPowLePowLeft_4 : 85 * y ^ 7 ≤ y ^ 8 := by
    have e : y ^ 8 = y ^ 7 * y := by ring
    rw [e]
    nlinarith [pow_nonneg hy0.le 7]
  have hLe_77 : y ^ 6 ≤ y ^ 7 := by
    have e : y ^ 7 = y ^ 6 * y := by ring
    rw [e]
    nlinarith
  constructor
  · rw [e5, e6, hPowLePowLeft, a3, a1]
    have hPowIdentity_928 : 0 ≤ y ^ 7 := by positivity
    have k1Impl : 80 * y ^ 6 + 4 * Θ ^ C ≤ y ^ 8 := by linarith
    calc 4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹) = (80 * y ^ 6 + 4 * Θ ^ C) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right k1Impl hz
  · intro x hx0 hx
    rw [e5, e6, hPowLePowLeft, a3, a1]
    have s1 : x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y * (84 * y ^ 6) :=
      mul_le_mul (by linarith) hPrimrecSuccEqTotalDegree (by positivity) (by linarith)
    have key : y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y ^ 8 := by
      have e : y * (84 * y ^ 6) = 84 * y ^ 7 := by ring
      linarith
    calc y ^ 6 * (y ^ 9)⁻¹ + x * (4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹))
        = (y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C)) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right key hz

end ArtinLSeries.Filter.RpowNegRpowPosOfPosTheory_3
