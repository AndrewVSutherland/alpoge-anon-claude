module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound9
public import P.BoxTileEstimates.ShearedBoxEstimates.ResIdentity
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound10
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeLog
public import P.RationalPointApproximation.FamilyOperations.DistBound
public import P.BoxTileEstimates.ShearedBoxEstimates.RangeIoiEq
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsLocSubmodule
public import P.BoxTileEstimates.ShearedBoxEstimates.CardIffValuationIdentity
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

private theorem coefficientNormLeTrans_2 {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hT : (100 : ℝ) ≤ sc.T)
    (logInProof_149 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl rInProof_4 σ : Type} [Fintype σ] {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : PrimePrimeLogPosTilesData c' sc g e st m l L q₀ N Q H) :
    PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have isPreconnectedInProof_12 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ coefficientNormInProof hcc
  have hCStrictBound : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ logInProof_149 hcc
  refine { h with posCardLe := fun α => ?_, hLe_4 := fun α => ?_, hPowBound_17 := fun α => ?_, tilesInProof := fun π => ?_ }
  · have h1 := h.posCardLe α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.hLe_4 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.hPowBound_17 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.tilesInProof π
    have hH : 0 ≤ H := le_trans zero_le_one h.oneBound_4
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

private theorem lamBound_14 {c : ℕ} (hc : 1 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (logInProof_149 : Real.log (g.β * sc.T) ≤ Θ) (logInProof_151 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    linarith
  have hBaseIdentity_4 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨hTBound_2, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.logLe_2
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.oneLeLog_8
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have hG1Impl : (1 : ℝ) ≤ sc.G := le_trans coefficientNormInProof sc.maxBound
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hG1Impl) coefficientNormInProof
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

private theorem powBoundInProof_383 {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

private theorem powBoundInProof_1056 {k σ S Dg existsNumberFieldFinrank ny evalTaylor_4 T powBoundAlgebraMap_2 stdInProof_6 Φ frameInProof_99 M algebraMapInProof hi ϖ hDim_4 hLogIdentity_108 : ℝ}
    (hk1Impl : 1 ≤ k) (hσ : 1 ≤ σ) (hT : 0 < T) (coefficientNormInProof : 1 ≤ T) (hM : 1 ≤ M) (hValueNonneg_173 : 0 ≤ hLogIdentity_108) (hMBound_13 : hLogIdentity_108 ≤ M) (hLe_89 : σ ≤ hDim_4)
    (hhi : 0 ≤ hi) (hϖ : 0 ≤ ϖ) (hAlgebraMapLeT : 0 ≤ algebraMapInProof) (hValueNonneg_67 : 0 ≤ powBoundAlgebraMap_2) (hValueNonneg_112 : 0 ≤ stdInProof_6) (hTBound_3 : powBoundAlgebraMap_2 ≤ Φ) (hLe_122 : stdInProof_6 ≤ Φ)
    (castAddCard : 1 ≤ Φ) (coeffInProof_58 : (14 * algebraMapInProof + 4) * Φ ≤ frameInProof_99)
    (hupImpl : existsNumberFieldFinrank ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + stdInProof_6 * M * (hi ^ 2 + M * k ^ 2 * hDim_4 + k ^ 2 * σ ^ 2 / T))
    (hcs : ny ≤ S + T⁻¹)
    (hlowImpl : k * σ * S - Dg - (algebraMapInProof * powBoundAlgebraMap_2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * hLogIdentity_108) + k * σ * T⁻¹) ≤ evalTaylor_4) :
    existsNumberFieldFinrank + (k * σ) ^ 2 * ny - 2 * (k * σ) * evalTaylor_4 ≤
      frameInProof_99 * M * (k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * hDim_4 + k ^ 2 * σ ^ 2 / T) := by
  have hk0Impl : 0 ≤ k := by linarith
  have algebraMapInProof_146 : 0 ≤ σ := by linarith
  have hA : 0 ≤ k * σ := mul_nonneg hk0Impl algebraMapInProof_146
  have hM0Impl : 0 ≤ M := by linarith
  have mvPowerSeriesConstantCoeff_4 : 0 ≤ Φ := le_trans hValueNonneg_67 hTBound_3
  have hb₁ : 0 ≤ k * hi * σ * ϖ := by positivity
  have hb₂ : 0 ≤ hi ^ 2 := sq_nonneg _
  have hLeTransIdentity_128 : 0 ≤ hDim_4 := le_trans algebraMapInProof_146 hLe_89
  have hMulIdentity_15 : 0 ≤ M * k ^ 2 * hDim_4 := by positivity
  have hNormLtOne : 0 ≤ k ^ 2 * σ ^ 2 / T := by positivity
  have hT' : k ^ 2 * σ ^ 2 / T = (k * σ) ^ 2 * T⁻¹ := by rw [div_eq_mul_inv]; ring
  have hMulNonneg_2 : k * σ * (k * σ * T⁻¹) = k ^ 2 * σ ^ 2 / T := by rw [hT']; ring
  obtain ⟨E, hE⟩ : ∃ E, E = algebraMapInProof * powBoundAlgebraMap_2 * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogIdentity_108) := ⟨_, rfl⟩
  obtain ⟨E3, hMap_3⟩ : ∃ E3, E3 = algebraMapInProof * powBoundAlgebraMap_2 * ((k + 1) * (σ / T ^ 2) * hLogIdentity_108) := ⟨_, rfl⟩
  have hsplit : algebraMapInProof * powBoundAlgebraMap_2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * hLogIdentity_108) = E + E3 := by rw [hE, hMap_3]; ring
  rw [hsplit] at hlowImpl
  have e1 : (k * σ) ^ 2 * ny ≤ (k * σ) ^ 2 * S + k ^ 2 * σ ^ 2 / T := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg (k * σ))
    rw [hT']
    linarith [this, show (k * σ) ^ 2 * (S + T⁻¹) = (k * σ) ^ 2 * S + (k * σ) ^ 2 * T⁻¹ by ring]
  have e2 : 2 * (k * σ) * (k * σ * S - Dg - (E + E3 + k * σ * T⁻¹)) ≤ 2 * (k * σ) * evalTaylor_4 :=
    mul_le_mul_of_nonneg_left hlowImpl (by positivity)
  have e2' : 2 * (k * σ) * (k * σ * S - Dg - (E + E3 + k * σ * T⁻¹)) =
      2 * ((k * σ) ^ 2 * S) - 2 * (k * σ) * Dg - 2 * (k * σ) * E - 2 * (k * σ) * E3 - 2 * (k ^ 2 * σ ^ 2 / T) := by
    rw [← hMulNonneg_2]; ring
  have e0 : k ^ 2 * σ ^ 2 * S = (k * σ) ^ 2 * S := by ring
  have mulIdentity_22 : 2 * k * σ * Dg = 2 * (k * σ) * Dg := by ring
  have h1 : existsNumberFieldFinrank + (k * σ) ^ 2 * ny - 2 * (k * σ) * evalTaylor_4 ≤
      stdInProof_6 * M * (hi ^ 2 + M * k ^ 2 * hDim_4 + k ^ 2 * σ ^ 2 / T) + 3 * (k ^ 2 * σ ^ 2 / T) + 2 * (k * σ) * E +
        2 * (k * σ) * E3 := by
    linarith
  have h2b : 2 * (k * σ) * E3 ≤ 4 * algebraMapInProof * Φ * M * (k ^ 2 * σ ^ 2 / T) := by
    have powLePowIffRightOfLtOne : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ coefficientNormInProof
    have eT : σ / T ^ 2 = σ / T * T⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, pow_two, mul_inv]; ring
    have hq : σ / T ^ 2 ≤ σ / T := by
      rw [eT]; exact mul_le_of_le_one_right (div_nonneg algebraMapInProof_146 hT.le) powLePowIffRightOfLtOne
    have f1 : (k + 1) * (σ / T ^ 2) * hLogIdentity_108 ≤ (2 * k) * (σ / T) * M :=
      mul_le_mul (mul_le_mul (by linarith) hq (by positivity) (by positivity)) hMBound_13 hValueNonneg_173 (by positivity)
    have f2 : k * σ * ((2 * k) * (σ / T) * M) = 2 * M * (k ^ 2 * σ ^ 2 / T) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have f3Impl : 2 * (k * σ) * E3 ≤ 2 * algebraMapInProof * powBoundAlgebraMap_2 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by
      calc 2 * (k * σ) * E3 = 2 * algebraMapInProof * powBoundAlgebraMap_2 * (k * σ * ((k + 1) * (σ / T ^ 2) * hLogIdentity_108)) := by rw [hMap_3]; ring
        _ ≤ 2 * algebraMapInProof * powBoundAlgebraMap_2 * (k * σ * ((2 * k) * (σ / T) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hA) (by positivity)
        _ = 2 * algebraMapInProof * powBoundAlgebraMap_2 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by rw [f2]
    have f4 := mul_le_mul_of_nonneg_left hTBound_3 (by positivity : (0 : ℝ) ≤ 4 * algebraMapInProof * M * (k ^ 2 * σ ^ 2 / T))
    calc 2 * (k * σ) * E3 ≤ 2 * algebraMapInProof * powBoundAlgebraMap_2 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := f3Impl
      _ = (4 * algebraMapInProof * M * (k ^ 2 * σ ^ 2 / T)) * powBoundAlgebraMap_2 := by ring
      _ ≤ (4 * algebraMapInProof * M * (k ^ 2 * σ ^ 2 / T)) * Φ := f4
      _ = 4 * algebraMapInProof * Φ * M * (k ^ 2 * σ ^ 2 / T) := by ring
  have h2 : 2 * (k * σ) * E ≤ 10 * algebraMapInProof * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * hDim_4) := by
    have u1 : (k + 1) * 2 * hLogIdentity_108 ≤ 4 * k * M := by
      have a1 : (k + 1) * 2 * hLogIdentity_108 ≤ (2 * k) * 2 * hLogIdentity_108 :=
        mul_le_mul_of_nonneg_right (by linarith) hValueNonneg_173
      have a2 : 4 * k * hLogIdentity_108 ≤ 4 * k * M := mul_le_mul_of_nonneg_left hMBound_13 (by linarith)
      linarith
    have primrecGtUnpair : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogIdentity_108) ≤
        M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hDim_4) := by
      have v1 : k * σ * ((k + 1) * 2 * hLogIdentity_108) ≤ k * σ * (4 * k * M) := mul_le_mul_of_nonneg_left u1 hA
      have v2 : M * (k ^ 2 * σ) ≤ M * (M * k ^ 2 * hDim_4) := by
        have w1Impl : k ^ 2 * σ ≤ k ^ 2 * hDim_4 := mul_le_mul_of_nonneg_left hLe_89 (sq_nonneg k)
        have w2Impl : k ^ 2 * hDim_4 ≤ M * (k ^ 2 * hDim_4) := le_mul_of_one_le_left (by positivity) hM
        have := le_trans w1Impl w2Impl
        have := mul_le_mul_of_nonneg_left this hM0Impl
        linarith [show M * (M * (k ^ 2 * hDim_4)) = M * (M * k ^ 2 * hDim_4) by ring]
      have e : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogIdentity_108) =
          M * (k * hi * σ * ϖ) + M * (k ^ 2 * σ) + k * σ * ((k + 1) * 2 * hLogIdentity_108) := by ring
      have e' : k * σ * (4 * k * M) = 4 * (M * (k ^ 2 * σ)) := by ring
      linarith
    have wittVector : 2 * (k * σ) * E = 2 * algebraMapInProof * powBoundAlgebraMap_2 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogIdentity_108)) := by
      rw [hE]; ring
    have u4 : 2 * algebraMapInProof * powBoundAlgebraMap_2 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * hLogIdentity_108)) ≤
        2 * algebraMapInProof * powBoundAlgebraMap_2 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hDim_4)) :=
      mul_le_mul_of_nonneg_left primrecGtUnpair (by positivity)
    have hNLeT_2 : 2 * algebraMapInProof * powBoundAlgebraMap_2 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hDim_4)) ≤
        2 * algebraMapInProof * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hDim_4)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hTBound_3 (by positivity)
    have hSupportEqSumLeCardNsmul : 2 * algebraMapInProof * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * hDim_4)) ≤
        10 * algebraMapInProof * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * hDim_4) := by
      have : 0 ≤ algebraMapInProof * Φ * M * (k * hi * σ * ϖ) := by positivity
      linarith
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * hDim_4 + k ^ 2 * σ ^ 2 / T := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h3 : stdInProof_6 * M * (hi ^ 2 + M * k ^ 2 * hDim_4 + k ^ 2 * σ ^ 2 / T) ≤ Φ * M * B := by
    have : hi ^ 2 + M * k ^ 2 * hDim_4 + k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h' : stdInProof_6 * M ≤ Φ * M := mul_le_mul_of_nonneg_right hLe_122 hM0Impl
    calc stdInProof_6 * M * (hi ^ 2 + M * k ^ 2 * hDim_4 + k ^ 2 * σ ^ 2 / T) ≤ stdInProof_6 * M * B :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ Φ * M * B := mul_le_mul_of_nonneg_right h' hB0
  have hMulEqOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Φ * M := one_le_mul_of_one_le_of_one_le castAddCard hM
  have h4 : 3 * (k ^ 2 * σ ^ 2 / T) ≤ 3 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h'' : B ≤ Φ * M * B := le_mul_of_one_le_left hB0 hMulEqOneLeMulOfOneLeOfOneLe_6
    linarith
  have h5 : 10 * algebraMapInProof * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * hDim_4) ≤ 10 * algebraMapInProof * Φ * M * B := by
    have h' : k * hi * σ * ϖ + M * k ^ 2 * hDim_4 ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have h6Impl := mul_le_mul_of_nonneg_right coeffInProof_58 (mul_nonneg hM0Impl hB0)
  have e6 : frameInProof_99 * M * B = frameInProof_99 * (M * B) := by ring
  rw [e6]
  have lamInProof_96 : 4 * algebraMapInProof * Φ * M * (k ^ 2 * σ ^ 2 / T) ≤ 4 * algebraMapInProof * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  linarith [h1, h2, h2b, h3, h4, h5, lamInProof_96, h6Impl]

set_option maxHeartbeats 800000 in
theorem exact (hS : NeZeroMeasurableConditionCondition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z →
    ∀ D : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, ValuationLamCondition ℓ D.saturatedFiltration v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T)) ∧
      ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
        dist (D.saturatedFiltration.fiber ((s : ℚ), 1))
            (((k : ℝ≥0) * σ') • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) ^ 2 ≤
          Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨mvPolynomialBound, hC⟩ := boxGt_2 hS 1
  obtain ⟨algebraMapInProof, hL⟩ := logBound_262 hS 1
  obtain ⟨countablePolynomial, hP⟩ := logBound_215 hS 1
  obtain ⟨spanBoundSubmodule, hI⟩ := logBound_197 hS 1
  obtain ⟨cF, hF⟩ := DistCommMeasureTheoryTheory.logBound_206 hS
  obtain ⟨isAdicCompleteSpan, hO⟩ := DistCommMeasureTheoryTheory.cardIffValuationIdentity hS
  refine ⟨mvPolynomialBound + algebraMapInProof + countablePolynomial + spanBoundSubmodule + cF + isAdicCompleteSpan + 100 * (algebraMapInProof + countablePolynomial + spanBoundSubmodule + 1) + 10, fun c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl
    lo hi hsupp hHiLeMul hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hm hQ logInProof_151 hH logInProof_149 J k ν hν hk3 hkT realInProof_57 hWeierstrassP σ' hσ1 realInProof_65 hsuppInProof hΛ Z hZImpl D hCastSuccIdentity hRMembership hDz => ?_⟩
  have hscImpl := lamBound_14 (by omega) hR hσ1 logInProof_149 logInProof_151 hΛ
  obtain ⟨hTBound_2, hBaseIdentity_4, hY0Impl, hTBound_3, hn, hMulEqBy_23⟩ := hscImpl
  have hPowEqHc_3 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ hBaseIdentity_4 hc') hG
  have hHcIdentity : ∀ c' : ℕ, c' ≤ c → PrimePrimeLogPosTilesData c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    coefficientNormLeTrans_2 hc' hTBound_2 hBaseIdentity_4 hY0Impl hsetImpl
  have isLtInProof_6 : ∀ c' : ℕ, c' ≤ c → ParWidthFactorialBoundTestData c' sc g := fun c' hc' => ParWidthFactorialBoundTestData.mono hc' hR
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) hk3)
  have hPowEqBy_276 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hEquivMapDomain (by norm_num)
  have hLoNonneg_2 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans hEquivMapDomain realInProof_65)
  have hHiNonneg : 0 ≤ hi := le_trans hLoNonneg_2.le hlh
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have castAddCard : (1 : ℝ) ≤ Θ ^ (cF + 2) := one_le_pow₀ (by linarith)
  have hPowEqPowLePowRight_143 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hPowEqPowLePowRight_140 : Θ ^ cF ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hPowLeT : ((100 * (algebraMapInProof + countablePolynomial + spanBoundSubmodule + 1) : ℕ) : ℝ) * Θ ^ (cF + 2) ≤ Θ ^ c :=
    powBoundInProof_383 (by omega) hTBound_3
  have hMBound_13 : √(Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hErr_3 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ^ 2 ≤ rangeIoi_4 sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC mvPolynomialBound le_rfl w sc g (isLtInProof_6 mvPolynomialBound (by omega)) (hPowEqHc_3 mvPolynomialBound (by omega)) e st m l L q₀ N Q H
      (hHcIdentity mvPolynomialBound (by omega)) J u hu).2.1 Z hZImpl
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  constructor
  · exact hO c (by omega) w sc g hR hG e st m l L q₀ N Q H hsetImpl lo hi hsupp hHiLeMul hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hm hQ logInProof_151 hH logInProof_149
      J ν hν hk3 hkT realInProof_57 hWeierstrassP σ' hσ1 realInProof_65 hsuppInProof hΛ Z hZImpl D hCastSuccIdentity hRMembership hDz
  · intro s hs zMod_271
    have hlowImpl := hL algebraMapInProof le_rfl w sc g (isLtInProof_6 algebraMapInProof (by omega)) (hPowEqHc_3 algebraMapInProof (by omega)) e st m l L q₀ N Q H (hHcIdentity algebraMapInProof (by omega))
      lo hi hsupp hHiLeMul hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hm hQ J ν hν hk3 hkT realInProof_57 σ' hσ1 realInProof_65 hsuppInProof (hMulEqBy_23 algebraMapInProof (by omega)) Z hZImpl (2 + (σ' : ℝ) / sc.T ^ 2)
      (by positivity) s hs zMod_271 D hCastSuccIdentity hDz
    rw [pow_one] at hlowImpl
    have hp : (((s : ℚ), (1 : ℚ)) : ℚ × ℚ) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hupImpl := hF cF le_rfl w sc g (isLtInProof_6 cF (by omega)) (hPowEqHc_3 cF (by omega)) e st m l L q₀ N Q H
      (hHcIdentity cF (by omega)) lo hi hsupp hHiLeMul hlh Θ hm hQ logInProof_151 logInProof_149 J ν hν hk3 hkT realInProof_57 (fun u => (hWeierstrassP u).1) σ' hσ1 realInProof_65
      hsuppInProof (hMulEqBy_23 cF (by omega)) Z hZImpl D hCastSuccIdentity hRMembership hDz _ hp
    have hcs := hErr_3 s hs
    rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_2]
    push_cast
    have hK : (14 * (algebraMapInProof : ℝ) + 4) * Θ ^ (cF + 2) ≤ Θ ^ c := by
      refine le_trans ?_ hPowLeT
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ countablePolynomial := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ spanBoundSubmodule := Nat.cast_nonneg _
      linarith
    refine le_trans (le_of_eq ?_) (powBoundInProof_1056 hk1Impl hEquivMapDomain (by linarith) (by linarith) hM1 (Real.sqrt_nonneg _) hMBound_13 hPowEqBy_276 hHiNonneg (Real.sqrt_nonneg _)
      (Nat.cast_nonneg algebraMapInProof) (by positivity) (by positivity) hPowEqPowLePowRight_143 hPowEqPowLePowRight_140 castAddCard hK hupImpl hcs hlowImpl)
    ring

end ArtinLSeries.BoxTileEstimates
