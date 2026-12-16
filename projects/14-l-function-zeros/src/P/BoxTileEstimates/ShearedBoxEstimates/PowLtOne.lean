module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DivDivEqMulDivInvEqOneDivTheory

theorem powLtOne_3 {o T G σ' k dEqAdd NF S K Λ hSumEqBy existsLinearMapMkContinuous frameIsForm sh : ℝ} (c₁ c : ℕ)
    (hT : 100 ≤ T) (hIndepGt : T ≤ G) (hσ : 1 ≤ σ') (hk0Impl : 0 ≤ k) (hkT : k ≤ T) (ho : o = (T ^ (c₁ + 10))⁻¹)
    (dirInProof_9 : 0 ≤ dEqAdd) (hCardLeR : dEqAdd ≤ T * G ^ 7) (hNFNonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * T + σ' + 4))
    (hS : S = dEqAdd + NF + G ^ 4 + 2) (hK : K = o ^ 2 / (8 * S + 4 * dEqAdd + 1))
    (hValueNonneg_125 : 0 ≤ hSumEqBy) (hSLeMul_2 : hSumEqBy ≤ k * (σ' * G ^ 20))
    (hLogIdentity_48 : existsLinearMapMkContinuous = 2 * dEqAdd * (hSumEqBy + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd))))
    (hfH : frameIsForm = hSumEqBy + dEqAdd ^ 2 * T ^ 2 + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)))
    (hc : 3 * c₁ + 100 ≤ c) (hΛ : (σ' * G * T) ^ c ≤ Λ)
    (hsh : sh ≤ (T ^ (c₁ + 10))⁻¹ + (T + 1) ^ 2 * (1 + T) / Λ) :
    sh + existsLinearMapMkContinuous / (K * Λ) + (frameIsForm + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) < 1 := by
  have hT0Impl : 0 < T := by linarith
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have algebraMapInProof_146 : 0 < σ' := by linarith
  set P : ℝ := T ^ (c₁ + 10) with lmulCharpoly_5
  have hEqInProof_38 : T ≤ P := le_self_pow₀ (by linarith) (by omega)
  have hP0 : 0 < P := by linarith
  have hDetEqBy : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ hG1Impl h
  have hMatrixIdentity_2 : ∀ a : ℕ, 0 < G ^ a := fun a => pow_pos hG0Impl a
  have hPowBound_95 : ∀ a : ℕ, G ^ a ≤ σ' * G ^ a := fun a => le_mul_of_one_le_left (hMatrixIdentity_2 a).le hσ
  have hKMembership_2 : k ≤ G := hkT.trans hIndepGt
  have hMap_15 : 1 ≤ G ^ 8 := one_le_pow₀ hG1Impl
  have hPowEqBy_379 : dEqAdd ≤ G ^ 8 := by
    calc dEqAdd ≤ T * G ^ 7 := hCardLeR
      _ ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right hIndepGt (hMatrixIdentity_2 7).le
      _ = G ^ 8 := by ring
  have hPowEqBy_257 : NF ≤ 6 * σ' * G ^ 2 := by
    have a1 : σ' * T ≤ σ' * G := mul_le_mul_of_nonneg_left hIndepGt algebraMapInProof_146.le
    have a2 : σ' ≤ σ' * G := le_mul_of_one_le_right algebraMapInProof_146.le hG1Impl
    have a3 : 1 ≤ σ' * G := one_le_mul_of_one_le_of_one_le hσ hG1Impl
    have hinImpl : σ' * T + σ' + 4 ≤ 6 * σ' * G := by linarith
    calc NF ≤ k * (σ' * T + σ' + 4) := hNF
      _ ≤ G * (6 * σ' * G) := mul_le_mul hKMembership_2 hinImpl (by positivity) hG0Impl.le
      _ = 6 * σ' * G ^ 2 := by ring
  have frameInProof_11 : S ≤ 10 * σ' * G ^ 8 := by
    have h1 := hDetEqBy 2 8 (by norm_num)
    have h2 := hDetEqBy 4 8 (by norm_num)
    have h4 : σ' * G ^ 2 ≤ σ' * G ^ 8 := mul_le_mul_of_nonneg_left h1 algebraMapInProof_146.le
    have h5 := hPowBound_95 8
    rw [hS]
    linarith
  have hS2 : 2 ≤ S := by
    have := (hMatrixIdentity_2 4).le
    rw [hS]
    linarith
  set den : ℝ := 8 * S + 4 * dEqAdd + 1 with renameElim
  have hden0Impl : 0 < den := by linarith
  have hden : den ≤ 85 * σ' * G ^ 8 := by
    have h5 := hPowBound_95 8
    linarith
  have hPowEqBy_635 : hSumEqBy ≤ σ' * G ^ 21 := by
    calc hSumEqBy ≤ k * (σ' * G ^ 20) := hSLeMul_2
      _ ≤ G * (σ' * G ^ 20) := mul_le_mul_of_nonneg_right hKMembership_2 (by positivity)
      _ = σ' * G ^ 21 := by ring
  have differentiableOnEqExp : Real.log (2 * dEqAdd) ≤ 2 * G ^ 8 := (Real.log_le_self (by positivity)).trans (by linarith)
  have hT2Impl : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
  have hL : T ^ 2 + Real.log (2 * dEqAdd) ≤ 3 * G ^ 8 := by
    have := hDetEqBy 2 8 (by norm_num)
    linarith
  have hDistEqBy_2 : dEqAdd ^ 2 ≤ G ^ 16 := by
    calc dEqAdd ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ dirInProof_9 hPowEqBy_379 2
      _ = G ^ 16 := by ring
  have hW : 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) ≤ 6000 * G ^ 24 := by
    calc 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) ≤ 2000 * dEqAdd ^ 2 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2000 * G ^ 16 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDistEqBy_2 (by norm_num)) (by positivity)
      _ = 6000 * G ^ 24 := by ring
  have hPowEqMulLeMulOfNonnegLeft_30 : σ' * G ^ 21 ≤ σ' * G ^ 24 := mul_le_mul_of_nonneg_left (hDetEqBy 21 24 (by norm_num)) algebraMapInProof_146.le
  have zModCastHom_3 := hPowBound_95 24
  have hPowEqBy_681 : existsLinearMapMkContinuous ≤ 12002 * σ' * G ^ 32 := by
    rw [hLogIdentity_48]
    have hY : hSumEqBy + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd)) ≤ 6001 * σ' * G ^ 24 := by linarith
    calc 2 * dEqAdd * (hSumEqBy + 2000 * dEqAdd ^ 2 * (T ^ 2 + Real.log (2 * dEqAdd))) ≤ 2 * dEqAdd * (6001 * σ' * G ^ 24) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ 2 * G ^ 8 * (6001 * σ' * G ^ 24) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12002 * σ' * G ^ 32 := by ring
  have hPowEqBy_515 : frameIsForm ≤ 6002 * σ' * G ^ 24 := by
    rw [hfH]
    have h1 : dEqAdd ^ 2 * T ^ 2 ≤ G ^ 16 * G ^ 2 := mul_le_mul hDistEqBy_2 hT2Impl (by positivity) (by positivity)
    have h2 : G ^ 16 * G ^ 2 ≤ σ' * G ^ 24 := by
      calc G ^ 16 * G ^ 2 = G ^ 18 := by ring
        _ ≤ G ^ 24 := hDetEqBy 18 24 (by norm_num)
        _ ≤ σ' * G ^ 24 := zModCastHom_3
    linarith
  have hMapSubLeIdentity : 2000 * S * (2 * S / o) = 4000 * S ^ 2 * P := by
    rw [ho, div_inv_eq_mul]; ring
  have hPowEqBy_336 : S ^ 2 ≤ 100 * σ' ^ 2 * G ^ 16 := by
    calc S ^ 2 ≤ (10 * σ' * G ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) frameInProof_11 2
      _ = 100 * σ' ^ 2 * G ^ 16 := by ring
  have hExpIdentity_26 : 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16 * P) := by
    have : 4000 * S ^ 2 ≤ 400000 * (σ' ^ 2 * G ^ 16) := by linarith
    calc 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16) * P := mul_le_mul_of_nonneg_right this hP0.le
      _ = 400000 * (σ' ^ 2 * G ^ 16 * P) := by ring
  set Z : ℝ := σ' ^ 2 * G ^ 32 * P with powerSeries_62
  have hZ0 : 0 ≤ Z := by positivity
  have rangeConsConsEmpty : σ' ≤ σ' ^ 2 := by nlinarith
  have z1Impl : σ' * G ^ 32 ≤ Z := by
    calc σ' * G ^ 32 ≤ σ' ^ 2 * G ^ 32 := mul_le_mul_of_nonneg_right rangeConsConsEmpty (hMatrixIdentity_2 32).le
      _ ≤ σ' ^ 2 * G ^ 32 * P := le_mul_of_one_le_right (by positivity) (by linarith)
  have z2Impl : σ' * G ^ 24 ≤ σ' * G ^ 32 := mul_le_mul_of_nonneg_left (hDetEqBy 24 32 (by norm_num)) algebraMapInProof_146.le
  have powMemAddSubmonoid : G ^ 20 ≤ σ' * G ^ 32 := (hDetEqBy 20 32 (by norm_num)).trans (hPowBound_95 32)
  have finCasesExacts : σ' ^ 2 * G ^ 16 * P ≤ Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDetEqBy 16 32 (by norm_num)) (by positivity)) hP0.le
  have hquotInProof_2 : existsLinearMapMkContinuous + (frameIsForm + G ^ 20 + 2000 * S * (2 * S / o)) ≤ 500000 * Z := by
    rw [hMapSubLeIdentity]
    linarith
  have hPowEqPowLePowRight_15 : 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) ≤ Λ := by
    have hb1 : 1 ≤ σ' * G * T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hσ hG1Impl) (by linarith)
    have h1 : (σ' * G * T) ^ (3 * c₁ + 100) ≤ Λ := le_trans (pow_le_pow_right₀ hb1 hc) hΛ
    rw [mul_pow, mul_pow] at h1
    have e1 : σ' ^ 3 ≤ σ' ^ (3 * c₁ + 100) := pow_le_pow_right₀ hσ (by omega)
    have e2 : G ^ 40 ≤ G ^ (3 * c₁ + 100) := hDetEqBy _ _ (by omega)
    have e3Impl : 10 ^ 12 * P ^ 3 ≤ T ^ (3 * c₁ + 100) := by
      have e : T ^ (3 * c₁ + 100) = T ^ 70 * P ^ 3 := by
        rw [lmulCharpoly_5, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      have hPowEqLeTrans_26 : (10 : ℝ) ^ 12 ≤ T ^ 70 :=
        calc (10 : ℝ) ^ 12 ≤ 100 ^ 70 := by norm_num
          _ ≤ T ^ 70 := pow_le_pow_left₀ (by norm_num) hT 70
      exact mul_le_mul_of_nonneg_right hPowEqLeTrans_26 (by positivity)
    calc 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) = σ' ^ 3 * G ^ 40 * (10 ^ 12 * P ^ 3) := by ring
      _ ≤ σ' ^ (3 * c₁ + 100) * G ^ (3 * c₁ + 100) * T ^ (3 * c₁ + 100) :=
          mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3Impl (by positivity) (by positivity)
      _ ≤ Λ := h1
  have hClosedBallMembership : 0 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by positivity
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hPowEqPowLePowRight_15
  have htrImpl : existsLinearMapMkContinuous / (K * Λ) + (frameIsForm + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) ≤ 1 / 100 := by
    rw [← add_div]
    have hMulEqLtOfLtOfLe : K * Λ = Λ / (den * P ^ 2) := by
      rw [hK, ho]
      field_simp
    rw [hMulEqLtOfLtOfLe, div_div_eq_mul_div, div_le_iff₀ hValueNonneg_23]
    calc (existsLinearMapMkContinuous + (frameIsForm + G ^ 20 + 2000 * S * (2 * S / o))) * (den * P ^ 2)
        ≤ (500000 * Z) * (den * P ^ 2) := mul_le_mul_of_nonneg_right hquotInProof_2 (by positivity)
      _ ≤ (500000 * Z) * (85 * σ' * G ^ 8 * P ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (by positivity)) (by positivity)
      _ = 42500000 * (σ' ^ 3 * G ^ 40 * P ^ 3) := by rw [powerSeries_62]; ring
      _ ≤ 1 / 100 * Λ := by linarith
  have hEDistinct : sh ≤ 1 / 50 := by
    have h1 : P⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (T + 1) ^ 2 * (1 + T) / Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ hValueNonneg_23]
      have h3 : (T + 1) ^ 2 * (1 + T) ≤ 8 * T ^ 3 := by
        have h4 : (T + 1) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc (T + 1) ^ 2 * (1 + T) = (T + 1) ^ 3 := by ring
          _ ≤ (2 * T) ^ 3 := h4
          _ = 8 * T ^ 3 := by ring
      have h5 : T ^ 3 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by
        calc T ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hT0Impl.le hEqInProof_38 3
          _ ≤ σ' ^ 3 * G ^ 40 * P ^ 3 :=
            le_mul_of_one_le_left (by positivity)
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ) (one_le_pow₀ hG1Impl))
      linarith
    linarith
  linarith

end ArtinLSeries.BoxTileEstimates.DivDivEqMulDivInvEqOneDivTheory
