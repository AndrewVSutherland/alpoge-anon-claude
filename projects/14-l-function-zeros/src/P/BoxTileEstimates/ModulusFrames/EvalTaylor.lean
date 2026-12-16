module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.ModulusFrames.SqrtNonneg
public import P.BoxTileEstimates.ModulusFrames.ExceptionalLeErr

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory.OneLeMulOfOneLeOfOneLeSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

def sqrtLog_6 (T S Hx : ℝ) : ℝ :=
  S ^ 10 * (20 * Real.sqrt Hx * (1 + Real.log (Real.sqrt Hx / (1 / (4 * T * S ^ 10)))))

def sqrtInProof_18 (S Hx : ℝ) : ℝ := S ^ 10 * (2000 * (Real.sqrt Hx + 1))

def evalTaylor (IsDomainHenselianLocalRingCondition T S M β n z t L D W ε evalTaylor_4 evalTaylor_3 o R : ℝ) : ℝ :=
  D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
    t * L * (evalTaylor_4 + evalTaylor_3 ^ 2 / (2 * S ^ 10)) + IsDomainHenselianLocalRingCondition * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
    sqrtInProof_18 S (3 * z * M) +
    2000 * (R + sqrtLog_6 T S (3 * z * M) + 4) * Real.log (32 * (R + sqrtLog_6 T S (3 * z * M) + 4) * T)

theorem sqrtBound_25 (IsDomainHenselianLocalRingCondition : ℝ) (extInProof_5 : 0 < IsDomainHenselianLocalRingCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ),
    SubmoduleSubmoduleConditionCondition c sc g S z → ∀ (σ : Type) [Fintype σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ),
    Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (R D o ε L W evalTaylor_4 evalTaylor_3 : ℝ), 1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ →
      0 ≤ ε → ε ≤ 1 → 0 ≤ L → L ≤ 2 * z → 0 ≤ W →
      evalTaylor_4 ≤ 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) →
      0 ≤ evalTaylor_3 → evalTaylor_3 ≤ Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      2 * (R + sqrtLog_6 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) ≤ 4 * sc.T ^ 2 ∧
      2 * (R + sqrtLog_6 sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) + 1 ≤
        2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
      evalTaylor IsDomainHenselianLocalRingCondition sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (expInProof_25 sc g) L D W ε evalTaylor_4 evalTaylor_3 o R ≤
        2 * g.β * sc.T ∧
      evalTaylor IsDomainHenselianLocalRingCondition sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (expInProof_25 sc g) L D W ε evalTaylor_4 evalTaylor_3 o R ≤
        D - W + ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := by
  refine ⟨10 ^ 6 + ⌈IsDomainHenselianLocalRingCondition⌉₊ + 40, fun c hc sc g S z separableInProof_20 σ _ N a q Ω hF hcard R D o ε L W evalTaylor_4 evalTaylor_3 hR1 hRT hD0 hMulIdentity_35
    hONonneg_2 ho hε0 hSubMemPow hL0Impl hL hW hSqrtBound_5 hValueNonneg_58 hSqrtBound_2 => ?_⟩
  obtain ⟨⟨-, -⟩, hStepIdentity_2⟩ := separableInProof_20.logBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hScEqHT_2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hPowIdentity_441 : sc.T ^ c ≤ g.β := hStepIdentity_2.2.2.1
  have filterInProof_54 : 0 < g.β := by linarith
  obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hcard
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hlo : 0 < sc.lo := lt_of_lt_of_le (pow_pos (mul_pos filterInProof_54 (by linarith)) c) hStepIdentity_2.2.2.2.1
  have hY : 0 < sc.Y := lt_of_lt_of_le hlo (le_trans (sc.existsComputableEffectiveCase P hP).1 (sc.existsComputableEffectiveCase P hP).2)
  have hq0Impl : (0 : ℝ) < q α :=
    lt_of_lt_of_le (mul_pos (pow_pos hY _) (pow_pos (mul_pos filterInProof_54 (by linarith)) c)) (hF.oneBound_36 α)
  have hqnImpl : 0 < q α := by exact_mod_cast hq0Impl
  have mvPowerSeriesPderiv : (1 : ℝ) ≤ Ω α := by exact_mod_cast Nat.pos_of_dvd_of_pos (hF.hDvd α) hqnImpl
  have hPowEqLeTrans_14 : sc.T ^ c ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) mvPowerSeriesPderiv) (hF.hPowBound_42 α)
  have hLogEqBy_47 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9, sc.tEqLeSelfPowLe]
  have hzcImpl : (c : ℝ) ≤ z := by
    calc (c : ℝ) ≤ c * Real.log sc.T := le_mul_of_one_le_right (by positivity) hLogEqBy_47
      _ = Real.log (sc.T ^ c) := (Real.log_pow sc.T c).symm
      _ ≤ Real.log (q α) := Real.log_le_log (by positivity) hPowEqLeTrans_14
      _ ≤ z := hF.hCardBound α
  have hcR : ((10 ^ 6 + ⌈IsDomainHenselianLocalRingCondition⌉₊ + 40 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
  push_cast at hcR
  have hPowEqMapPow_3 : (10 : ℝ) ^ 6 ≤ z := by linarith [(Nat.cast_nonneg ⌈IsDomainHenselianLocalRingCondition⌉₊ : (0 : ℝ) ≤ ⌈IsDomainHenselianLocalRingCondition⌉₊)]
  have hCoeffMemS : z ≤ S := separableInProof_20.mulLeDim
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hST : S ^ 40 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hS1 (by omega)) separableInProof_20.hPowBound_19
  have hPowBound_72 : sc.T ^ 4 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowIdentity_441
  have hCS : IsDomainHenselianLocalRingCondition ≤ S := by linarith [Nat.le_ceil IsDomainHenselianLocalRingCondition]
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hM
  have hcard1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.posCardLe
  have hM1 : 1 ≤ M := by rw [hM]; push_cast; exact one_le_mul_of_one_le_of_one_le hcard1 hN1
  have hLogLePow_14 : M ≤ S * sc.T ^ (1 / 10 : ℝ) := by
    rw [hM]; push_cast
    exact mul_le_mul hF.card_le hF.expBound_3 (Nat.cast_nonneg _) (by linarith)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hnz : (sc.n : ℝ) ≤ z := separableInProof_20.addBound_6
  have ht0Impl : 0 ≤ expInProof_25 sc g := by unfold expInProof_25; positivity
  have ht : expInProof_25 sc g ≤ 2 * sc.n * g.β := by
    unfold expInProof_25
    have := mul_le_mul_of_nonneg_left separableInProof_20.expBound_4 (by positivity : (0 : ℝ) ≤ sc.n * g.β)
    linarith
  obtain ⟨hSqrtNonneg_2, h1, h2⟩ := SqrtOneDivInvEqMulTheory.sqrtNonneg hPowEqMapPow_3 hCoeffMemS hST hM1 hLogLePow_14 hR1 hRT
  have h4 := HeightLogHeightCondition_4.exceptionalLeErr (C := IsDomainHenselianLocalRingCondition) (D := D) (evalTaylor_4 := evalTaylor_4) extInProof_5 hCS hPowEqMapPow_3 hCoeffMemS hST hPowBound_72 hM1 hn1 hnz ht0Impl ht
    hL0Impl hL hW hε0 hSubMemPow hONonneg_2 ho hSqrtBound_5 hValueNonneg_58 hSqrtBound_2 hR1 hSqrtNonneg_2 h1
  have h4Impl : evalTaylor IsDomainHenselianLocalRingCondition sc.T S M g.β sc.n z (expInProof_25 sc g) L D W ε evalTaylor_4 evalTaylor_3 o R ≤
      D - W + M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := h4
  refine ⟨h1, h2, ?_, h4Impl⟩
  set x : ℝ := sc.T ^ (1 / 10 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hPowLeS_5 : x ^ 10 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have mvPolynomialInProof_11 : S ^ 4 ≤ x := by
    refine (pow_le_pow_iff_left₀ (by positivity) hx0 (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
    rw [hPowLeS_5, ← pow_mul]; exact hST
  have hTsumNonnegIdentity : (10 : ℝ) ^ 24 ≤ S ^ 4 := by
    calc (10 : ℝ) ^ 24 = ((10 : ℝ) ^ 6) ^ 4 := by norm_num
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hx1 : 21 ≤ x := by linarith
  have hbrImpl : 20 * ε * sc.n * z ^ 2 + 9 / z ≤ 21 * S ^ 3 := by
    have hz1Impl : 9 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hPowEqBy_192 : ε * sc.n * z ^ 2 ≤ S ^ 3 := by
      calc ε * sc.n * z ^ 2 ≤ 1 * z * z ^ 2 := by gcongr
        _ = z ^ 3 := by ring
        _ ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) hCoeffMemS 3
    linarith [one_le_pow₀ (n := 3) hS1]
  have hMb : M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ sc.T := by
    calc M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ (S * x) * (21 * S ^ 3) :=
          mul_le_mul hLogLePow_14 hbrImpl (by positivity) (by positivity)
      _ = 21 * S ^ 4 * x := by ring
      _ ≤ x * x * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx1 mvPolynomialInProof_11 (by positivity) hx0) hx0
      _ ≤ x ^ 10 := by
          have : x * x * x = x ^ 3 := by ring
          rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = sc.T := hPowLeS_5
  have hb := mul_le_mul_of_nonneg_left hMb filterInProof_54.le
  have he : M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) = g.β * (M * (20 * ε * sc.n * z ^ 2 + 9 / z)) := by ring
  linarith

end ArtinLSeries.SqrtFrameTheory.OneLeMulOfOneLeOfOneLeSqrtTheory
