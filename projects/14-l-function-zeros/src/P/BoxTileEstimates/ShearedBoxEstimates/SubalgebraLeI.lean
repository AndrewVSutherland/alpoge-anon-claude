module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.OneLeSqrtHITheory

theorem xLeY_4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem subalgebraLeI {k σ' Y Yb Xb realInProof_139 xNeZeroIsHomogeneousXNotMem NF o ε T M Θ c Pl lo hi ϖ q g subalgebraInProof_3 Dg I I' r e₀ : ℝ}
    (hk : 3 ≤ k) (hkT : k ≤ T) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (hONonneg_2 : 0 ≤ o) (hPrimrecSuccIdentity : o ≤ 1) (hPowBound_115 : o * T ^ 10 ≤ ε)
    (hY0Impl : 0 ≤ Y) (hYBound_3 : Y ≤ Yb) (hTBound_10 : Yb ≤ T) (hClosedBallMembership : 0 ≤ Xb) (hNormLeT : Xb ≤ T) (hValueNonneg_135 : 0 ≤ realInProof_139) (hXLePow : realInProof_139 ≤ Xb)
    (hValueNonneg_142 : 0 ≤ xNeZeroIsHomogeneousXNotMem) (hTBound_12 : xNeZeroIsHomogeneousXNotMem ≤ T)
    (hcaseImpl : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (hPowLeMul_6 : Yb ^ 2 ≤ 2 * M * Θ) (hPlNonneg : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 200 ≤ c) (hValueNeZero_16 : 0 ≤ ϖ) (hOneLeLo : 1 ≤ lo) (hLoLeHi_2 : lo ≤ hi) (hMulBound_60 : 4 * lo ≤ k * σ')
    (hq : q = √M * Θ * ϖ) (hg0 : 0 ≤ g) (evalEvalInProof_15 : g ≤ o)
    (hNFNonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * Xb + σ' * o + 4) + (lo * xNeZeroIsHomogeneousXNotMem + lo * g + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (hValueNonneg_51 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * subalgebraInProof_3 - Dg - 2 * Pl -
        ((((k + 1) * (σ' * o + 4 + lo * g) + k * σ' * o + lo * (q + o)) * Yb) +
          o * (k * (σ' * (realInProof_139 + o)) + lo * (xNeZeroIsHomogeneousXNotMem + q + o))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - (k * (3 * (σ' * o) + 10) + (3 * (lo * g) + 10)) * Y ≤ I) :
    k * σ' * subalgebraInProof_3 - Dg - (c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 + k * σ' * ε) ≤ I := by
  have hk0Impl : 0 ≤ k := by linarith
  have algebraMapInProof_146 : 0 ≤ σ' := by linarith
  have hHI : 0 ≤ Yb := hY0Impl.trans hYBound_3
  have hMulLeCard : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le (by linarith) hσ
  have hLoNonneg_2 : 0 ≤ lo := by linarith
  have hK0 : 0 ≤ k * σ' := by linarith
  have hU : 0 ≤ k * σ' * o := mul_nonneg hK0 hONonneg_2
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have logInProof_158 : Y ≤ T := hYBound_3.trans hTBound_10
  have hbig : 2 * Pl + 14 * (k + 1) * Yb + lo * q * Yb + o * (lo * q) ≤
      c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 := by
    rcases hcaseImpl with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl hPlNonneg
      have hY : Yb = 0 :=
        le_antisymm (xLeY_4 hHI le_rfl (by linarith [hPowLeMul_6])) hHI
      have hq' : q = 0 := by simp [hq]
      rw [hP, hY, hq']
      simp
    · have hM0Impl : 0 ≤ M := by linarith
      have hFrameIdentity_4 : 0 ≤ Θ := by linarith
      have hs0 : 0 ≤ √M := Real.sqrt_nonneg _
      have hss : √M ^ 2 = M :=    Real.sq_sqrt hM0Impl
      have hs1' : 1 ≤ √M := Real.one_le_sqrt.mpr hM
      have hs1 : √M ≤ M := by
        calc √M ≤ √M * √M := le_mul_of_one_le_right hs0 hs1'
          _ = M := Real.mul_self_sqrt hM0Impl
      have hTBound_3 : Θ ≤ Θ ^ 2 := le_self_pow₀ hΘ (by norm_num)
      have hq0Impl : 0 ≤ q := by rw [hq]; exact mul_nonneg (mul_nonneg hs0 hFrameIdentity_4) hValueNeZero_16
      have hMulEqOneLeMulOfOneLeOfOneLe_15 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM hΘ
      have hMulEqBy_160 : Yb ≤ 2 * M * Θ := by
        rcases le_total Yb 1 with h | h
        · linarith
        · have : Yb ≤ Yb ^ 2 := le_self_pow₀ h (by norm_num)
          linarith
      have hqleImpl : q ≤ M * Θ ^  2 * ϖ := by
        have h1 : √M * Θ ≤ M *    Θ ^ 2 := mul_le_mul hs1 hTBound_3 hFrameIdentity_4 hM0Impl
        rw [hq]
        exact mul_le_mul_of_nonneg_right h1 hValueNeZero_16
      have hV0 : 0 ≤ M * Θ ^ 2    * ϖ := by positivity
      have hPowEqBy_325 : q * Yb ≤ 2 * (M * Θ ^ 2 * ϖ) := by
        have hsq : (q * Yb) ^ 2 ≤ (2 * (M * Θ ^ 2 * ϖ)) ^ 2 := by
          have e : (q * Yb) ^ 2 = M * Θ ^ 2 * ϖ ^ 2 * Yb ^ 2 := by
            calc (q * Yb) ^ 2 = √M ^ 2 * Θ ^ 2 * ϖ ^ 2 * Yb ^ 2 := by rw [hq]; ring
              _ = M * Θ ^ 2 *     ϖ ^ 2 * Yb ^ 2 := by rw [hss]
          rw [e]
          have h1 : M * Θ ^ 2     * ϖ ^ 2 * Yb ^ 2 ≤ M * Θ ^ 2 * ϖ ^ 2 * (2 * M * Θ) :=
            mul_le_mul_of_nonneg_left hPowLeMul_6 (by positivity)
          have hCarrierBound : Θ ≤ 2 * Θ ^ 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left hCarrierBound (by positivity : 0 ≤ 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2))
          have e2 : M * Θ ^ 2     * ϖ ^ 2 * (2 * M * Θ) = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * Θ := by ring
          have e3Impl : (2 * (M * Θ ^ 2 * ϖ)) ^ 2 = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * (2 * Θ ^ 2) := by ring
          rw [e3Impl]
          linarith
        exact xLeY_4             (mul_nonneg hq0Impl hHI) (by linarith) hsq
      have hLogIdentity_92 : lo * q ≤ hi  * (M * Θ ^ 2 * ϖ) := mul_le_mul hLoLeHi_2 hqleImpl hq0Impl (by linarith)
      have hPowIdentity_591 : lo * (q *    Yb) ≤ hi * (2 * (M * Θ ^ 2 * ϖ)) :=
        mul_le_mul hLoLeHi_2 hPowEqBy_325 (mul_nonneg hq0Impl hHI) (by linarith)
      have hLogEqMulNonneg_5 : o * (lo * q) ≤ lo * q := mul_le_of_le_one_left (mul_nonneg hLoNonneg_2 hq0Impl) hPrimrecSuccIdentity
      have hAddEqMulLeMul_2 : (k + 1) * Yb ≤ (2 * k) * (2 * M * Θ) := mul_le_mul (by linarith) hMulEqBy_160 hHI (by linarith)
      have hPowEqMulLeMulOfNonnegLeft_12 : M * Θ ≤ M *  Θ ^ 2 := mul_le_mul_of_nonneg_left hTBound_3 hM0Impl
      have hPowEqMulLeMulOfNonnegLeft_25 : k * (M * Θ)  ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hPowEqMulLeMulOfNonnegLeft_12 hk0Impl
      have hPolynomialGtAlgebraMap : 0 ≤ k * (M * Θ ^ 2) := by positivity
      have hMem_31 : M ≤ k * (M * Θ ^ 2) := by
        have h1 : M ≤ M * Θ ^     2 := le_mul_of_one_le_right hM0Impl (by linarith)
        have h2 : M * Θ ^ 2 ≤     k * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have hcWImpl := mul_le_mul_of_nonneg_right hc hPolynomialGtAlgebraMap
      have hPowEqMulNonneg_10 : 0 ≤ hi * (M  * Θ ^ 2 * ϖ) := mul_nonneg (by linarith) hV0
      have hcVImpl := mul_le_mul_of_nonneg_right hc hPowEqMulNonneg_10
      have h6Impl : c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 =
          c * (k * (M * Θ ^ 2))   / 2 + c * (hi * (M * Θ ^ 2 * ϖ)) / 2 := by ring
      have e7Impl : lo * q * Yb = lo * (q * Yb) := by ring
      rw [h6Impl, e7Impl]
      linarith
  have hMulIdentity_378 : lo ≤ k * σ' / 4 := by linarith
  have hMulEqBy_180 : lo * o ≤ k * σ' * o / 4 := by
    have := mul_le_mul_of_nonneg_right hMulIdentity_378 hONonneg_2
    linarith
  have hlg : lo * g ≤ k * σ' * o / 4 := le_trans (mul_le_mul_of_nonneg_left evalEvalInProof_15 hLoNonneg_2) hMulEqBy_180
  have hValueNonneg_53 : 0 ≤ lo * g := mul_nonneg hLoNonneg_2 hg0
  have hk1Impl : k + 1 ≤ 2 * k := by linarith
  have hAddIdentity_287 : k + 1 ≤ 2 * T := by linarith
  have hA1 : (k + 1) * (σ' * o) ≤ 2 * (k * σ' * o) := by
    have := mul_le_mul_of_nonneg_right hk1Impl (mul_nonneg algebraMapInProof_146 hONonneg_2)
    linarith
  have hA2 : (k + 1) * (lo * g) ≤ (2 * T) * (k * σ' * o / 4) := mul_le_mul hAddIdentity_287 hlg hValueNonneg_53 (by linarith)
  have hS1 : (k + 1) * (σ' * o + lo * g) * Yb ≤ (2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4)) * T := by
    have h : (k + 1) * (σ' * o + lo * g) ≤ 2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4) := by
      have e : (k + 1) * (σ' * o + lo * g) = (k + 1) * (σ' * o) + (k + 1) * (lo * g) := by ring
      linarith
    exact mul_le_mul h hTBound_10 hHI (by positivity)
  have hS2 : k * σ' * o * Yb ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left hTBound_10 hU
  have frameInProof_2 : lo * o * Yb ≤ k * σ' * o / 4 * T := mul_le_mul hMulEqBy_180 hTBound_10 hHI (by positivity)
  have hAddIdentity_420 : k * σ' * o * (realInProof_139 + o) ≤ k * σ' * o * (T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have hAddIdentity_174 : lo * o * (xNeZeroIsHomogeneousXNotMem + o) ≤ k * σ' * o / 4 * (T + 1) :=
    mul_le_mul hMulEqBy_180 (by linarith) (by linarith) (by positivity)
  have hSubringIdentityEqLeMaxOfLeRight : o ≤ k * σ' * o := le_mul_of_one_le_left hONonneg_2 hMulLeCard
  have frameInProof_12 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr logInProof_158 hY0Impl hONonneg_2
    have h2 : o * T ≤ k * σ' * o * T := mul_le_mul_of_nonneg_right hSubringIdentityEqLeMaxOfLeRight (by linarith)
    linarith
  have hAddEqBy_181 : NF + Y ≤ k * σ' * (3 * T + 10) := by
    have h1 : k * σ' * Xb ≤ k * σ' * T := mul_le_mul_of_nonneg_left hNormLeT hK0
    have h2 : k * σ' * o ≤ k * σ' := mul_le_of_le_one_right hK0 hPrimrecSuccIdentity
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right hk0Impl hσ
    have h4 : lo * xNeZeroIsHomogeneousXNotMem ≤ k * σ' / 4 * T := mul_le_mul hMulIdentity_378 hTBound_12 hValueNonneg_142 (by positivity)
    have h5 : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) hMulLeCard
    have e1 : k * (σ' * Xb + σ' * o + 4) = k * σ' * Xb + k * σ' * o + 4 * k := by ring
    linarith
  have hPowBound_77 : (NF + Y) * e₀ ≤ k * σ' * (3 * T + 10) * (11 * o) :=
    mul_le_mul hAddEqBy_181 he₀ hValueNonneg_51 (by positivity)
  have hsnInProof : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ hValueNonneg_51 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by
      have h3 : o * o ≤ o := mul_le_of_le_one_left hONonneg_2 hPrimrecSuccIdentity
      have e : (11 * o) ^ 2 = 121 * (o * o) := by ring
      linarith
    linarith
  have hMulEqMulLeMulOfNonnegLeft_11 : k * σ' * o * Y ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left logInProof_158 hU
  have hMulEqMulLeMul_7 : lo * g * Y ≤ k * σ' * o / 4 * T := mul_le_mul hlg logInProof_158 hY0Impl (by positivity)
  have hAddEqMulLeMulOfNonnegLeft_2 : (k + 1) * Y ≤ (k + 1) * Yb := mul_le_mul_of_nonneg_left hYBound_3 (by linarith)
  have hPowEqBy_622 : 43 * T + 173 ≤ T ^ 2 := by
    have h1 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
    have e : T ^ 2 = T * T := by ring
    linarith
  have hderivPowAt : (2 : ℝ) ≤ T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ coefficientNormInProof (by norm_num)))
  have hExpBound_10 : 2 * T ^ 2 ≤ T ^ 10 := by
    calc 2 * T ^ 2 ≤ T ^ 8 * T ^ 2 := mul_le_mul_of_nonneg_right hderivPowAt (sq_nonneg T)
      _ = T ^ 10 := by ring
  have extInProof := mul_le_mul_of_nonneg_left hPowEqBy_622 hU
  have hU2Impl := mul_le_mul_of_nonneg_left hExpBound_10 hU
  have hNormLeExp : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left hPowBound_115 hK0
  have hUT : 0 ≤ k * σ' * o * T := by positivity
  linarith [hI', hI, hbig, hS1, hS2, frameInProof_2, hAddIdentity_420, hAddIdentity_174, frameInProof_12, hPowBound_77, hsnInProof, hMulEqMulLeMulOfNonnegLeft_11, hMulEqMulLeMul_7, hAddEqMulLeMulOfNonnegLeft_2, extInProof, hU2Impl, hNormLeExp]

end ArtinLSeries.BoxTileEstimates.OneLeSqrtHITheory
