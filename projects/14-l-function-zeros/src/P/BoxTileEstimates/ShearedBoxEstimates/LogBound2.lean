module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.HIOneLeMulOfOneLeOfOneLeTheory

theorem logBound_55 {k σ' Y Yb Xb NF o ε T M Θ c Pl hw subalgebraInProof_3 Dg I I' r e₀ : ℝ}
    (hk : 1 ≤ k) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (hONonneg_2 : 0 ≤ o) (hPrimrecSuccIdentity : o ≤ 1) (hPowBound_115 : o * T ^ 10 ≤ ε)
    (hY0Impl : 0 ≤ Y) (hYBound_3 : Y ≤ Yb) (hTBound_10 : Yb ≤ T) (hClosedBallMembership : 0 ≤ Xb) (hNormLeT : Xb ≤ T) {realInProof_139 : ℝ} (hValueNonneg_135 : 0 ≤ realInProof_139) (hXLePow : realInProof_139 ≤ Xb)
    (hcaseImpl : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (hMulBound_54 : Yb ≤ 2 * M * Θ) (hPlNonneg : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 60 ≤ c) (hw0 : 0 ≤ hw)
    (hNFNonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * Xb + σ' * o + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (hValueNonneg_51 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * subalgebraInProof_3 - Dg - 2 * Pl - (k * ((σ' * o + 4) + σ' * o) * Yb + o * (k * (σ' * (realInProof_139 + o)))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - k * (3 * (σ' * o) + 10) * Y ≤ I) :
    k * σ' * subalgebraInProof_3 - Dg - (c * Θ ^ 2 * (M * (hw + k)) / 2 + k * σ' * ε) ≤ I := by
  have hk0Impl : 0 ≤ k := by linarith
  have algebraMapInProof_146 : 0 ≤ σ' := by linarith
  have hHI : 0 ≤ Yb := hY0Impl.trans hYBound_3
  have hMulLeCard : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le hk hσ
  have hbig : 2 * Pl + 14 * (k * Yb) ≤ c * Θ ^ 2 * (M * (hw + k)) / 2 := by
    rcases hcaseImpl with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl hPlNonneg
      have hY : Yb = 0 := le_antisymm (by simpa using hMulBound_54) hHI
      subst hP hY
      simp
    · have hM0Impl : 0 ≤ M := by linarith
      have hFrameIdentity_4 : 0 ≤ Θ := by linarith
      have hTBound_3 : Θ ≤ Θ ^ 2 := by nlinarith
      have hMBound_10 : M ≤ M * Θ ^ 2 := le_mul_of_one_le_right hM0Impl (by nlinarith)
      have h1 : Yb ≤ 2 * (M * Θ ^ 2) := by
        have : M * Θ ≤ M * Θ ^    2 := mul_le_mul_of_nonneg_left hTBound_3 hM0Impl
        linarith
      have h2 : k * Yb ≤ k * (2 * (M * Θ ^ 2)) := mul_le_mul_of_nonneg_left h1 hk0Impl
      have h3 : M * Θ ^ 2 ≤ k     * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) hk
      have h4 : 30 * (k * (M *    Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) / 2 := by
        have : 0 ≤ k * (M * Θ     ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right hc this
        linarith
      have h5 : 0 ≤ c * Θ ^ 2     * (M * hw) / 2 := by
        have : 0 ≤ c := by linarith
        positivity
      have h6Impl : c * Θ ^ 2 * (M * (hw + k)) / 2 = c * (k * (M * Θ ^ 2)) / 2 + c * Θ ^ 2 * (M * hw) / 2 := by ring
      linarith
  have eReal_11 : 0 ≤ k * σ' * o := by positivity
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hExpBound_10 : 40 * T ≤ T ^ 10 := by
    have h9Impl : (100 : ℝ) ≤ T ^ 9 := le_trans hT (le_self_pow₀ coefficientNormInProof (by norm_num))
    calc 40 * T ≤ T ^ 9 * T := by nlinarith
      _ = T ^ 10 := by ring
  have hs1 : 5 * (k * σ' * o) * Yb ≤ 5 * (k * σ' * o) * T := mul_le_mul_of_nonneg_left hTBound_10 (by positivity)
  have hs2Impl : o * (k * (σ' * (realInProof_139 + o))) ≤ k * σ' * o * (T + 1) := by
    have : realInProof_139 + o ≤ T + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left this eReal_11
    have e : o * (k * (σ' * (realInProof_139 + o))) = k * σ' * o * (realInProof_139 + o) := by ring
    rw [e]; exact h
  have hEquivIdentity : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr (hYBound_3.trans hTBound_10) hY0Impl hONonneg_2
    have h2 : o * T ≤ k * σ' * o * T := by
      have h := mul_le_mul_of_nonneg_right hMulLeCard (by positivity : 0 ≤ o * T)
      have e : k * σ' * o * T = k * σ' * (o * T) := by ring
      rw [e]; linarith
    linarith
  have hAddEqBy_220 : NF + Y ≤ k * σ' * (2 * T + 5) := by
    have h1 : k * (σ' * Xb) ≤ k * σ' * T := by
      have h := mul_le_mul_of_nonneg_left hNormLeT (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * Xb) = k * σ' * Xb := by ring
      rw [e]; exact h
    have h2 : k * (σ' * o) ≤ k * σ' := by
      have h := mul_le_mul_of_nonneg_left hPrimrecSuccIdentity (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * o) = k * σ' * o := by ring
      rw [e]; simpa using h
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right hk0Impl hσ
    have h4 : Y ≤ k * σ' * T := by
      have : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) hMulLeCard
      linarith [hYBound_3.trans hTBound_10]
    have e1 : k * (σ' * Xb + σ' * o + 4) = k * (σ' * Xb) + k * (σ' * o) + 4 * k := by ring
    have e2 : k * σ' * (2 * T + 5) = 2 * (k * σ' * T) + 5 * (k * σ') := by ring
    linarith
  have hSBound_4 : (NF + Y) * e₀ ≤ 11 * (k * σ' * o) * (2 * T + 5) := by
    have h1 : (NF + Y) * e₀ ≤ (k * σ' * (2 * T + 5)) * (11 * o) :=
      mul_le_mul hAddEqBy_220 he₀ hValueNonneg_51 (by positivity)
    linarith
  have absDiv : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ hValueNonneg_51 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by nlinarith
    have h3 : o ≤ k * σ' * o := le_mul_of_one_le_left hONonneg_2 hMulLeCard
    linarith
  have finsuppSingle_53 : 5 * (k * σ' * o) * Yb + o * (k * (σ' * (realInProof_139 + o))) + r * Y + (NF + Y) * e₀ + e₀ ^ 2 / 2 ≤
      k * σ' * ε := by
    have h0 : 30 * T + 117 ≤ T ^ 10 := le_trans (by linarith) hExpBound_10
    have h1 : k * σ' * o * (30 * T + 117) ≤ k * σ' * o * T ^ 10 := mul_le_mul_of_nonneg_left h0 eReal_11
    have h2 : k * σ' * o * T ^ 10 ≤ k * σ' * ε := by
      have : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left hPowBound_115 (by positivity)
      linarith [this]
    have hMulIdentity_531 : 0 ≤ k * σ' * o * T := by positivity
    linarith
  have hValuationEqBy_4 : k * (3 * (σ' * o) + 10) * Y ≤ 3 * (k * σ' * o) * Yb + 10 * (k * Yb) := by
    have : k * (3 * (σ' * o) + 10) * Y ≤ k * (3 * (σ' * o) + 10) * Yb :=
      mul_le_mul_of_nonneg_left hYBound_3 (by positivity)
    have e : k * (3 * (σ' * o) + 10) * Yb = 3 * (k * σ' * o) * Yb + 10 * (k * Yb) := by ring
    linarith
  have hexpImpl : k * ((σ' * o + 4) + σ' * o) * Yb = 2 * (k * σ' * o) * Yb + 4 * (k * Yb) := by ring
  linarith

end ArtinLSeries.BoxTileEstimates.HIOneLeMulOfOneLeOfOneLeTheory
