module
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.SqrtLeSqrtSqrtSqTheory

theorem powBoundInProof_426 {c n k : ℕ} {T G σ' hi subringInProof_16 η δ₁ Λ Y p : ℝ} (hc : 6 ≤ c) (hT : 100 ≤ T) (hIndepGt : T ≤ G)
    (hσ : 1 ≤ σ') (hn : (n : ℝ) ≤ T) (hk : (k : ℝ) ≤ T) (hHiNonneg : 0 ≤ hi) (hhi : 4 * hi ≤ k * σ')
    (insertOnePoint : subringInProof_16 ≤ 10 * (σ' + hi) * T) (hη : η ≤ 5 * (σ' + hi)) (hδ₁ : δ₁ ≤ 1)
    (hΛ : (σ' * G * T) ^ c ≤ Λ) (hYBound_4 : Λ ≤ Y ^ 2) (hY0Impl : 0 ≤ Y) (hY : Y ≤ 2 * p) :
    16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ p ∧ 8 * √(n : ℝ) * ((k + 1) * (subringInProof_16 + η + (σ' + hi) * δ₁)) ≤ p := by
  have hT0Impl : (0 : ℝ) ≤ T := by linarith
  have algebraMapInProof_146 : (0 : ℝ) ≤ σ' := by linarith
  have hn0Impl : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk0Impl : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs1 : σ' * T ^ 2 ≤ σ' * G * T := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hIndepGt hT0Impl) algebraMapInProof_146
    nlinarith [h]
  have hA1 : 1 ≤ σ' * T ^ 2 := by nlinarith
  have hSumUnivSixIdentity : (σ' * T ^ 2) ^ 6 ≤ Λ := by
    calc (σ' * T ^ 2) ^ 6 ≤ (σ' * G * T) ^ 6 := pow_le_pow_left₀ (by linarith) hs1 6
      _ ≤ (σ' * G * T) ^ c := pow_le_pow_right₀ (by linarith) hc
      _ ≤ Λ := hΛ
  have hLamIdentity_3 : (σ' * T ^ 2) ^ 3 ≤ Y := by
    by_contra hlt
    push_neg at hlt
    have hA0Impl : 0 ≤ (σ' * T ^ 2) ^ 3 := by positivity
    have h2 : Y ^ 2 < ((σ' * T ^ 2) ^ 3) ^ 2 := by nlinarith
    have h3 : ((σ' * T ^ 2) ^ 3) ^ 2 = (σ' * T ^ 2) ^ 6 := by ring
    linarith
  have hp : (σ' * T ^ 2) ^ 3 / 2 ≤ p := by linarith
  have hA3 : (σ' * T ^ 2) ^ 3 = σ' ^ 3 * T ^ 6 := by ring
  have hσ2 : 1 ≤ σ' ^ 2 := by nlinarith
  have hEqInProof_48 : σ' ≤ σ' ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hσ2 algebraMapInProof_146
    have e : σ' * σ' ^ 2 = σ' ^ 3 := by ring
    linarith
  have subgroupInProof_18 : σ' * T ^ 6 ≤ σ' ^ 3 * T ^ 6 := mul_le_mul_of_nonneg_right hEqInProof_48 (by positivity)
  have hT2Impl : 100 * T ≤ T ^ 2 := by nlinarith
  have hEquivIdentity_4 : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  have hPowEqPowLePowRight_73 : σ' * T ^ 4 * 100 ≤ σ' * T ^ 4 * T ^ 2 := mul_le_mul_of_nonneg_left hEquivIdentity_4 (by positivity)
  have hPowIdentity_970 : σ' * T ^ 4 * T ^ 2 = σ' * T ^ 6 := by ring
  have hbig : 50 * (σ' * T ^ 4) ≤ (σ' * T ^ 2) ^ 3 / 2 := by linarith
  have hMulLeCard : (k : ℝ) * σ' ≤ T * σ' := mul_le_mul_of_nonneg_right hk algebraMapInProof_146
  have hLogLeT_2 : hi ≤ T * σ' / 4 := by linarith
  refine ⟨?_, ?_⟩
  · have hn2 : (n : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hn0Impl hn 2
    have e1 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) ≤ T ^ 2 * (T + 2) :=
      mul_le_mul hn2 (by linarith) (by positivity) (by positivity)
    have e2 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi ≤ T ^ 2 * (T + 2) * (T * σ' / 4) :=
      mul_le_mul e1 hLogLeT_2 hHiNonneg (by positivity)
    have e3Impl : σ' * T ^ 3 * 2 ≤ σ' * T ^ 3 * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e4 : σ' * T ^ 3 * T = σ' * T ^ 4 := by ring
    have e5 : T ^ 2 * (T + 2) * (T * σ' / 4) = (σ' * T ^ 3 * T + σ' * T ^ 3 * 2) / 4 := by ring
    have e6 : 16 * (n : ℝ) ^ 2 * (k + 2) * hi = 16 * ((n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi) := by ring
    rw [e6]
    linarith
  · have hX1 : (σ' + hi) * δ₁ ≤ (σ' + hi) * 1 := mul_le_mul_of_nonneg_left hδ₁ (by linarith)
    have hNormLeT : hi * T ≤ T * σ' / 4 * T := mul_le_mul_of_nonneg_right hLogLeT_2 hT0Impl
    have hX2 : σ' * T * 100 ≤ σ' * T * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have varsX : σ' * 100 ≤ σ' * T := mul_le_mul_of_nonneg_left hT algebraMapInProof_146
    have hSubringIdentity_47 : subringInProof_16 ≤ 10 * σ' * T + 10 * (hi * T) := by nlinarith [insertOnePoint]
    have hX : subringInProof_16 + η + (σ' + hi) * δ₁ ≤ 3 * (σ' * T ^ 2) := by nlinarith
    have hsq : √(n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ T ^ 2 := by nlinarith
      calc √(n : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt h1
        _ = T := Real.sqrt_sq hT0Impl
    have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hc1 : 8 * √(n : ℝ) * ((k : ℝ) + 1) ≤ 8 * T * (2 * T) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc 8 * √(n : ℝ) * ((k + 1) * (subringInProof_16 + η + (σ' + hi) * δ₁))
        = (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (subringInProof_16 + η + (σ' + hi) * δ₁) := by ring
      _ ≤ (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (8 * T * (2 * T)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = 48 * (σ' * T ^ 4) := by ring
      _ ≤ (σ' * T ^ 2) ^ 3 / 2 := by
        have h0 : 0 ≤ σ' * T ^ 4 := by positivity
        linarith
      _ ≤ p := hp

end ArtinLSeries.BoxTileEstimates.SqrtLeSqrtSqrtSqTheory
