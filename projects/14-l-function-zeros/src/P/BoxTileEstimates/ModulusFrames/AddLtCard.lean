module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace ArtinLSeries.MeanDisjointFilterTheory.HyySqrtMulSelfTheory

theorem addLtCard (c₂ : ℕ) {S z k N T β t : ℝ} (hS : 100 ≤ S) (hz0Impl : 0 ≤ z) (hCoeffMemS : z ≤ S) (hk1Impl : 1 ≤ k)
    (hkS : k ≤ S) (hN : S ^ 20 ≤ N) (cardInProof_125 : N ^ 10 ≤ T) (hT : S ^ 30 ≤ T) (hβ : T ^ 30 ≤ β) (ht0Impl : 0 ≤ t)
    (ht : t ≤ 2 * z * β) :
    N * (k * (β / (2 * T))) + N * ((S ^ 7)⁻¹ * (10 * t * √(k * z))) +
        (√N * (√(k * (z + 1)) + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * √(k * z)) +
        (√N * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * √(k * N * z)) ≤ k * N * β / S ^ 4 ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
          Real.log (2 * (N * (S ^ c₂ + 2)) / (N ^ 2 * S ^ 10)⁻¹) ≤
        2 * (k * N) * β * S ^ (2 * c₂ + 13) := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hSneImpl : S ≠ 0 := hS0.ne'
  have hValueNonneg_28 : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
  have inlInr : 0 < N := by linarith
  have hFractionalIdealDistinct : N ≠ 0 := inlInr.ne'
  have hHyy_2 : 100 ≤ N := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith [one_le_pow₀ (n := 30) hS1]
  have hT0Impl : 0 < T := by linarith
  have hTT : T ≤ T ^ 30 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have filterInProof_54 : 0 < β := by linarith
  have hNBound_10 : N ^ 10 ≤ β := by linarith
  have hLogEqBy_28 : 16 ≤ S ^ 10 := by linarith [le_self_pow₀ (n := 10) hS1 (by norm_num)]
  refine ⟨?_, ?_⟩
  · have hMulIdentity_249 : √(k * N * z) = √N * √(k * z) := by
      rw [show k * N * z = N * (k * z) by ring, Real.sqrt_mul inlInr.le]
    rw [hMulIdentity_249]
    have hPowEqBy_631 : S ^ 10 ≤ √N := by
      have h := Real.sqrt_le_sqrt (show (S ^ 10) ^ 2 ≤ N by rw [← pow_mul]; exact hN)
      rwa [Real.sqrt_sq (by positivity)] at h
    have hPowEqSqSqrt_7 : √N ^ 2 = N := Real.sq_sqrt inlInr.le
    have hMulEqBy_210 : √(k * z) ≤ S := by
      have h := Real.sqrt_le_sqrt (show k * z ≤ S * S from mul_le_mul hkS hCoeffMemS hz0Impl hS0.le)
      rwa [Real.sqrt_mul_self hS0.le] at h
    have hAddEqBy_110 : √(k * (z + 1)) ≤ 2 * S := by
      have h := Real.sqrt_le_sqrt (show k * (z + 1) ≤ (2 * S) ^ 2 by
        have h1 := mul_le_mul hkS (show z + 1 ≤ S + 1 by linarith) (by linarith) hS0.le
        have h2 := mul_le_mul_of_nonneg_left hS1 hS0.le
        linarith)
      rwa [Real.sqrt_sq (by positivity)] at h
    set spanToList := √N with hsN
    set sk := √(k * z) with hsk
    set hyyInProof_6 := √(k * (z + 1)) with hyyInProof_4
    have hSqrtNonnegIdentity : 0 ≤ sk := Real.sqrt_nonneg _
    have hSqrtNonnegIdentity_9 : 0 ≤ hyyInProof_6 := Real.sqrt_nonneg _
    have hSqrtEqSqrtLeSqrt : 1 ≤ spanToList := le_trans (one_le_pow₀ hS1) hPowEqBy_631
    have htS : t ≤ 2 * S * β := by
      have := mul_le_mul_of_nonneg_right hCoeffMemS filterInProof_54.le
      linarith
    have hPowEqBy_324 : t * sk ≤ 2 * S ^ 2 * β := by
      have := mul_le_mul htS hMulEqBy_210 hSqrtNonnegIdentity (by positivity)
      linarith
    have kInProof : 0 ≤ 10 * t * sk := by positivity
    have hρ : 10 * t * sk ≤ 20 * S ^ 2 * β := by linarith
    set X := k * N * β / (5 * S ^ 4) with hX
    have hClosedBallMembership : 0 ≤ X := by positivity
    have hPowEqInvLeOneOfOneLe : (S ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
    have hPowIdentity_512 : 0 ≤ (S ^ 7)⁻¹ := by positivity
    have hkeyImpl : ∀ c : ℝ, c ≤ 20 → c * N * β / S ^ 5 ≤ X := by
      intro c hc
      rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmarkedImpl : 100 ≤ k * S := by
        have := mul_le_mul_of_nonneg_right hk1Impl hS0.le
        linarith
      have hMulMemO : 0 ≤ N * β * S ^ 4 := by positivity
      have ha := mul_le_mul_of_nonneg_left hmarkedImpl hMulMemO
      have hb := mul_le_mul_of_nonneg_left hc hMulMemO
      have e : N * β * S ^ 4 * (k * S) = k * N * β * S ^ 5 := by ring
      linarith
    have h1 : N * (k * (β / (2 * T))) ≤ X := by
      rw [show N * (k * (β / (2 * T))) = k * N * β / (2 * T) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have memComplSingletonIff_7 : 100 ≤ S ^ 26 := by linarith [le_self_pow₀ (n := 26) hS1 (by norm_num)]
      have hPowBound_74 : S ^ 30 = S ^ 4 * S ^ 26 := by ring
      have := mul_le_mul_of_nonneg_left memComplSingletonIff_7 (by positivity : (0 : ℝ) ≤ S ^ 4)
      linarith
    have h2 : N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ X := by
      calc N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ N * ((S ^ 7)⁻¹ * (20 * S ^ 2 * β)) := by gcongr
        _ = 20 * N * β / S ^ 5 := by field_simp; try ring
        _ ≤ X := hkeyImpl 20 (by norm_num)
    have h3 : (spanToList * (hyyInProof_6 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk) ≤ X := by
      have expInProof_148 : 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ = 16 / S ^ 10 by field_simp,
          div_le_one (by positivity)]
        exact hLogEqBy_28
      have hc : spanToList * (hyyInProof_6 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 4 * S * spanToList := by
        have ha : spanToList * (hyyInProof_6 + (S ^ 7)⁻¹) ≤ spanToList * (2 * S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have hMulEqLeMulOfOneLeLeft_18 : spanToList ≤ S * spanToList := le_mul_of_one_le_left (by linarith) hS1
        linarith
      have hPowEqLeTrans_16 : 400 * S ^ 7 ≤ k * spanToList := by
        have frameInProof_2 : 400 ≤ S ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hS 3
          norm_num at this
          linarith
        have e : S ^ 10 = S ^ 3 * S ^ 7 := by ring
        have h1 := mul_le_mul_of_nonneg_right frameInProof_2 (by positivity : (0 : ℝ) ≤ S ^ 7)
        have h2 := mul_le_mul_of_nonneg_right hk1Impl (by linarith : (0 : ℝ) ≤ spanToList)
        linarith
      calc (spanToList * (hyyInProof_6 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk)
          ≤ (4 * S * spanToList) * (20 * S ^ 2 * β) := mul_le_mul hc hρ kInProof (by positivity)
        _ ≤ X := by
          rw [hX, le_div_iff₀ (by positivity), ← hPowEqSqSqrt_7]
          have hb : 0 ≤ spanToList * β := by positivity
          have := mul_le_mul_of_nonneg_right hPowEqLeTrans_16 hb
          linarith
    have h4 : (spanToList * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (spanToList * sk)) ≤ X := by
      have hA : 1 ≤ spanToList * (S ^ 7)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have : S ^ 7 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
        linarith
      have hB : 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 4 * N * (N ^ 2 * S ^ 10)⁻¹ = 4 / (N * S ^ 10) by field_simp; try ring,
          div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by linarith)
          (by positivity : (0 : ℝ) ≤ S ^ 10)
        linarith
      have hc : spanToList * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 2 * (spanToList * (S ^ 7)⁻¹) := by linarith
      have hd : t * (spanToList * sk) ≤ spanToList * (2 * S ^ 2 * β) := by
        rw [show t * (spanToList * sk) = spanToList * (t * sk) by ring]
        exact mul_le_mul_of_nonneg_left hPowEqBy_324 (by linarith)
      calc (spanToList * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (spanToList * sk))
          ≤ (2 * (spanToList * (S ^ 7)⁻¹)) * (spanToList * (2 * S ^ 2 * β)) :=
            mul_le_mul hc hd (by positivity) (by positivity)
        _ = 4 * N * β / S ^ 5 := by rw [← hPowEqSqSqrt_7]; field_simp; try ring
        _ ≤ X := hkeyImpl 4 (by norm_num)
    have e5 : k * N * β / S ^ 4 = 5 * X := by rw [hX]; field_simp; try ring
    rw [e5]
    linarith
  · set y := S ^ c₂ with hy
    have hy1 : 1 ≤ y := one_le_pow₀ hS1
    have hpowImpl : S ^ (2 * c₂ + 13) = y ^ 2 * S ^ 13 := by rw [hy]; ring
    have hx : 2 * (N * (y + 2)) / (N ^ 2 * S ^ 10)⁻¹ = 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      rw [div_inv_eq_mul]; ring
    rw [hx, hpowImpl]
    have differentiableOnEqExp : Real.log (2 * N ^ 3 * (y + 2) * S ^ 10) ≤ 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * N ^ 3 * (y + 2) * S ^ 10)
      linarith
    have hPowBound_4 : 36000 ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hHyy_2 3
      norm_num at this
      linarith
    have extInProof_21 : N ^ 7 ≤ N ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hLe_105 : 36000 * N ^ 4 ≤ β := by
      have : 36000 * N ^ 4 ≤ N ^ 3 * N ^ 4 :=
        mul_le_mul_of_nonneg_right hPowBound_4 (by positivity)
      have e : N ^ 3 * N ^ 4 = N ^ 7 := by ring
      linarith
    have hyy' : y ≤ y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith : (0 : ℝ) ≤ y)
      nlinarith
    have hyyImpl : (y + 2) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
    have hPowEqLeSelfPow_10 : 1 ≤ S ^ 13 := one_le_pow₀ hS1
    have hk1' : y ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 ≤ y ^ 2 * S ^ 13 := le_mul_of_one_le_right (by positivity) hPowEqLeSelfPow_10
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) hk1Impl
      linarith [hyy']
    have hk2Impl : y ^ 2 * S ^ 10 ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 * S ^ 10 ≤ y ^ 2 * S ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) (by positivity)
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) hk1Impl
      linarith
    have hMulMemO : 0 ≤ N * β := by positivity
    calc N * (β * y) + N * 2000 * (N * (y + 2)) * Real.log (2 * N ^ 3 * (y + 2) * S ^ 10)
        ≤ N * (β * y) + N * 2000 * (N * (y + 2)) * (2 * N ^ 3 * (y + 2) * S ^ 10) := by
          gcongr
      _ = N * β * y + 4000 * N ^ 5 * (y + 2) ^ 2 * S ^ 10 := by ring
      _ ≤ N * β * y + 36000 * N ^ 4 * (N * y ^ 2 * S ^ 10) := by
          have := mul_le_mul_of_nonneg_left hyyImpl (by positivity : (0 : ℝ) ≤ 4000 * N ^ 5 * S ^ 10)
          linarith
      _ ≤ N * β * y + β * (N * y ^ 2 * S ^ 10) := by gcongr
      _ ≤ 2 * (k * N) * β * (y ^ 2 * S ^ 13) := by
          have h1 := mul_le_mul_of_nonneg_left hk1' hMulMemO
          have h2 := mul_le_mul_of_nonneg_left hk2Impl hMulMemO
          linarith

end ArtinLSeries.MeanDisjointFilterTheory.HyySqrtMulSelfTheory
