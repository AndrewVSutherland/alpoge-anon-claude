module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

theorem scIdentity_2 (c₁ : ℕ) (hc₁ : 1 ≤ c₁) :
    ∃ c : ℕ, ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → ∃ sc' : UltrafilterTendstoAtTopRepData,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 20 ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ ParWidthFactorialBoundTestData c₁ sc' g := by
  refine ⟨900 * c₁ + 100, fun sc g hR => ?_⟩
  obtain ⟨⟨he, hτ⟩, hK, hexpImpl, hPowBound_72, hLoBound_3, hLatticeEqBy_2, hlo, consValFinOne, hY⟩ := hR
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ coefficientNormInProof h
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have filterInProof_54 : (0 : ℝ) < g.β := g.hValuePos
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hSubmoduleIdentity_8 : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ hBaseIdentity_4 h
  have h1 : (sc.T ^ 20) ^ c₁ ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) hPowBound_72
  have h2 : (sc.T ^ 20) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) hPowBound_72
  have h3 : ((sc.T ^ 20) ^ c₁) ^ 2 ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have h3Impl : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul]; exact hmono (by omega)
  have hPowEqBy_262 : g.β * sc.T ^ 40 ≤ (g.β * sc.T) ^ 40 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ hAddBound_15 (by norm_num)
  have hPowEqOneLeMulOfOneLeOfOneLe_3 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ hAddBound_15 (by norm_num)
  have h4 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by gcongr
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ _ := hSubmoduleIdentity_8 (by omega)
  have h5 : ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 = (g.β * sc.T ^ 40) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul, ← pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ 40) ^ (20 * c₁) := by gcongr
      _ = (g.β * sc.T) ^ (40 * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := hSubmoduleIdentity_8 (by omega)
  have hPowEqLeTrans_4 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hX1 : (1 : ℝ) ≤ (sc.T ^ 20) ^ c₁ := one_le_pow₀ (one_le_pow₀ coefficientNormInProof)
  have hClosedBallMembership : (0 : ℝ) < (sc.T ^ 20) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have hNormLeT : sc.T ^ 20 ≤ (sc.T ^ 20) ^ c₁ := le_self_pow₀ (one_le_pow₀ coefficientNormInProof) (by omega)
  have hG0Impl : 0 ≤ sc.G := le_trans (by linarith [sc.tEqLeSelfPowLe]) sc.maxBound
  have he0 : 0 < sc.e := sc.valuePos
  have hMaxEqPowLePowRight : (0 : ℝ) < sc.T ^ (900 * c₁ + 100) := pow_pos hT0Impl _
  have hinv : sc.T ^ (900 * c₁ + 100) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ hMaxEqPowLePowRight he0]; exact he
  have hYX : ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (900 * c₁ + 100) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have hMaxEqBy_10 : sc.T ^ 20 ≤ max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ 20 ≤ g.β * sc.T ^ 20 := le_mul_of_one_le_left (by positivity) hAddBound_15
      _ ≤ (g.β * sc.T ^ 20) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := 20) coefficientNormInProof]) (by omega)
  have hAddEqLeTrans : g.β⁻¹ ≤ (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 := by
    have : (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 = ((sc.T ^ 20) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) / ((sc.T ^ 20) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans hLatticeEqBy_2
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.hPowBound
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ 20) ^ c₁ * sc.G * (sc.T ^ 20) ^ c₁ * sc.e = sc.G * (((sc.T ^ 20) ^ c₁) ^ 2 * sc.e) := by ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ 20, e := ((sc.T ^ 20) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁), lo := sc.lo, Y := sc.Y,
      existsComputableEffectiveCase := sc.existsComputableEffectiveCase, nBound := sc.nBound, hLogLeT := sc.hLogLeT.trans hPowEqLeTrans_4,
      tEqLeSelfPowLe := sc.tEqLeSelfPowLe.trans hPowEqLeTrans_4, maxBound := hMaxEqBy_10, valuePos := inv_pos.mpr hClosedBallMembership,
      addLeLog := by rw [one_div]; exact inv_anti₀ (by positivity) hNormLeT, valuePos_2 := inv_pos.mpr filterInProof_54,
      hPowBound_2 := hAddEqLeTrans, hPowBound := hΛ }
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, h1, h4.trans hLoBound_3, h4.trans hLatticeEqBy_2, hlo, ?_, hY⟩⟩
  · show (sc.T ^ 20) ^ c₁ * sc.e ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    have hXne : (sc.T ^ 20) ^ c₁ ≠ 0 := hClosedBallMembership.ne'
    calc (sc.T ^ 20) ^ c₁ * sc.e = ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e * ((sc.T ^ 20) ^ c₁)⁻¹ := by
          first | (field_simp; ring) | field_simp
      _ ≤ 1 * ((sc.T ^ 20) ^ c₁)⁻¹ := by gcongr
      _ = ((sc.T ^ 20) ^ c₁)⁻¹ := one_mul _
  · exact hK.trans hPowEqLeTrans_4
  · exact hexpImpl.trans hPowEqLeTrans_4
  · intro P hP
    obtain ⟨ha, hb⟩ := consValFinOne P hP
    refine ⟨ha, hb.trans ?_⟩
    gcongr

end ZeroFreeHalfPlane
