module
public import P.ResidueBoxFamilies.ProductApproximation.Base

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory
namespace Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

theorem powIdentity_485 : T ^ (1 / 1000 : ℝ) = s ^ 100 := by rw [b.powMemMul_5]; norm_num
theorem powIdentity_1019 : T ^ (1 / 2000 : ℝ) = s ^ 50 := by rw [b.powMemMul_5]; norm_num
theorem powIdentity_955 : T ^ (1 / 4000 : ℝ) = s ^ 25 := by rw [b.powMemMul_5]; norm_num

theorem logBound {U z M' : ℝ} (extInProof : T ^ (1 / 1000 : ℝ) / 32 ≤ U) (hU2Impl : U ≤ T ^ (1 / 1000 : ℝ) / 2)
    (hz : z ≤ carrierInProof_13) (hM' : M' ≤ Θ) :
    3 * (n : ℝ) * Real.log Y ≤ T ^ (1 / 2000 : ℝ) ∧ U + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      z + 20 * Real.log T + T ^ (1 / 2000 : ℝ) ≤ U ∧ Real.log h ≤ T ^ (1 / 4000 : ℝ) ∧
      3 * (n : ℝ) * Real.log Y + 2 * T ^ (1 / 4000 : ℝ) + 40 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      M' ≤ T ^ (1 / 100000 : ℝ) ∧ 3 * (n : ℝ) * Real.log Y ≤ carrierInProof_13 ^ 2 := by
  rw [b.powIdentity_485] at extInProof hU2Impl ⊢
  rw [b.powIdentity_1019, b.powIdentity_955, ← b.hSEqPow]
  have logInProof_151 := b.oneLeMulOfOneLeOfOneLe
  have hL := b.logBound_211
  have cardInProof_129 := b.hLe_20
  have hEInProof_7 := b.hLe_14
  have hTBound_3 : Θ ^ 2 ≤ s := b.powLeS_6 (by norm_num)
  have hOneStrictBound_2 : Θ ^ 1 ≤ s := b.powLeS_6 (by norm_num)
  have hs := b.sBound_17
  have hLamEqZeroLe : s ≤ s ^ 50 := b.sLePow_4 (by norm_num)
  have memComplSingletonIff_5 : s ≤ s ^ 25 := b.sLePow_4 (by norm_num)
  have hMulEqDivDiv : s ^ 100 = s ^ 50 * s ^ 50 := by ring
  have hPowIdentity_694 : s ^ 100 = s ^ 25 * s ^ 75 := by ring
  have hLogIdentity_60 : 100 * s ≤ s ^ 75 := b.mulLePow_81 (by norm_num)
  have hPowIdentity_840 : 100 * s ≤ s ^ 50 := b.mulLePow_81 (by norm_num)
  have hsq : 43 * Θ ≤ s := by nlinarith
  have hlh : Real.log h ≤ carrierInProof_13 := b.logBound_63.trans b.logBound_214
  have p1 : 100 * s ^ 50 ≤ s ^ 100 := by rw [hMulEqDivDiv]; nlinarith
  have p2 : 100 * s ^ 25 ≤ s ^ 100 := by rw [hPowIdentity_694]; nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem sqrtBound {R o rr r M z FiniteDimensionalStarCondition ρ : ℝ} (hR0Impl : 0 ≤ R) (hRBound_2 : R ≤ Θ) (hONonneg_2 : 0 ≤ o) (hPrimrecSuccIdentity : o ≤ 1) (hRrNonneg : 0 ≤ rr)
    (hrrImpl : rr ≤ carrierInProof_13) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hM1 : 1 ≤ M) (hMBound_10 : M ≤ Θ) (hz0Impl : 0 ≤ z) (hz : z ≤ carrierInProof_13)
    (hValueNonneg_31 : |FiniteDimensionalStarCondition| ≤ K) (hρ : ρ = rr + 2 * r) :
    FiniteDimensionalStarCondition * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + FiniteDimensionalStarCondition * Real.sqrt (rr + 1) * (o + 1) ≤
        12 * K * Θ ^ 4 ∧
      FiniteDimensionalStarCondition * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) ≤ T ∧ 1 ≤ ρ ∧ ρ ≤ 3 * Θ := by
  have cardInProof_129 := b.hLe_20
  have hEInProof_7 := b.hLe_14
  have hΘ := b.leTransLe
  have hL := b.logBound_211
  have hL1Impl := b.oneLeLog_17
  have hn := b.addBound_6
  have hK := b.hOneLeK
  have hPowEqBy_32 := b.kBound_4
  have hsq1 : Real.sqrt (M * z + 1) ≤ M * z + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) hz0Impl]
  have hsq2 : Real.sqrt (rr + 1) ≤ rr + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have cardInProof_128 : M * z ≤ Θ * Θ := mul_le_mul hMBound_10 (hz.trans hEInProof_7) hz0Impl (by linarith)
  have hP0 : 0 ≤ R + 1 + Real.sqrt (M * z + 1) * Real.log T := by positivity
  have hP : R + 1 + Real.sqrt (M * z + 1) * Real.log T ≤ 4 * Θ ^ 3 := by
    have h1 : Real.sqrt (M * z + 1) * Real.log T ≤ (Θ * Θ + 1) * Θ :=
      mul_le_mul (hsq1.trans (by linarith)) (hL.trans hEInProof_7) (by linarith) (by positivity)
    nlinarith
  have hAevalGtElim : 0 ≤ Real.sqrt (rr + 1) * (o + 1) := by positivity
  have hQ : Real.sqrt (rr + 1) * (o + 1) ≤ 4 * Θ := by
    have := mul_le_mul (hsq2.trans (by linarith : rr + 1 ≤ 2 * Θ)) (by linarith : o + 1 ≤ 2) (by linarith)
      (by linarith)
    linarith
  have hr2Impl : rr + 1 ≤ 2 * Θ := by linarith
  have algebraMapInProof_148 : 1 ≤ ρ := by rw [hρ]; linarith
  have hLe_69 : ρ ≤ 3 * Θ := by
    rw [hρ]; have : (r : ℝ) ≤ carrierInProof_13 := hrn.trans hn
    linarith
  have hX := mul_le_mul hP hr2Impl (by linarith) (by positivity)
  have hLeAbsSelfIdentity_4 : FiniteDimensionalStarCondition ≤ K := (le_abs_self FiniteDimensionalStarCondition).trans hValueNonneg_31
  refine ⟨?_, ?_, algebraMapInProof_148, hLe_69⟩
  · have e1 : FiniteDimensionalStarCondition * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + FiniteDimensionalStarCondition * Real.sqrt (rr + 1) * (o + 1) =
        FiniteDimensionalStarCondition * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) := by ring
    rw [e1]
    have h0 : 0 ≤ (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1) := by
      positivity
    calc FiniteDimensionalStarCondition * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1))
        ≤ K * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) :=
          mul_le_mul_of_nonneg_right hLeAbsSelfIdentity_4 h0
      _ ≤ K * (4 * Θ ^ 3 * (2 * Θ) + 4 * Θ) := by gcongr
      _ ≤ 12 * K * Θ ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Θ) (by norm_num : 1 ≤ 4)]
  · have e1 : FiniteDimensionalStarCondition * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) =
        FiniteDimensionalStarCondition * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := by ring
    rw [e1]
    have h0 : 0 ≤ ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)) := by positivity
    have h6Impl : Θ ^ 7 ≤ T := (b.powLeS_6 (by norm_num)).trans b.sLeT
    calc FiniteDimensionalStarCondition * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)))
        ≤ K * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := mul_le_mul_of_nonneg_right hLeAbsSelfIdentity_4 h0
      _ ≤ Θ * (3 * Θ * (4 * Θ ^ 3 * (2 * Θ))) := by gcongr
      _ = 24 * Θ ^ 6 := by ring
      _ ≤ Θ ^ 7 := by nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 6]
      _ ≤ T := h6Impl

theorem lamBound_12 {A ρ : ℝ} (algebraMapInProof_148 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hA : A ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 2) :
    (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 ∧ (⌈A⌉₊ : ℝ) ≤ h * T := by
  have hh := b.oneLeH
  have hK := b.hOneLeK
  have hPowEqBy_32 := b.kBound_4
  have hΘ := b.leTransLe
  have h1 : (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 := by
    rcases le_or_gt A 0 with hA0Impl | hA0Impl
    · rw [Nat.ceil_eq_zero.mpr hA0Impl]; push_cast
      have h0 : 0 ≤ h * ρ * (K * Θ ^ 4) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by positivity))
      nlinarith
    · linarith [Nat.ceil_lt_add_one hA0Impl.le]
  refine ⟨h1, h1.trans ?_⟩
  have h7 : Θ ^ 7 ≤ T := (b.powLeS_6 (by norm_num)).trans b.sLeT
  have h2 : 7 / 5 * ρ * (12 * K * Θ ^ 4) + 3 ≤ Θ ^ 7 := by
    have : 7 / 5 * ρ * (12 * K * Θ ^ 4) ≤ 7 / 5 * (3 * Θ) * (12 * Θ * Θ ^ 4) := by gcongr
    have e7Impl : Θ ^ 7 = Θ * Θ ^ 6 := by ring
    have h6Impl : 1 ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hΘ (by positivity : (0:ℝ) ≤ Θ ^ 6)]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h7) (by linarith : (0:ℝ) ≤ h)]

end Base

namespace Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

theorem powBoundInProof_810 {ρ rr D : ℝ} (algebraMapInProof_148 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hRrNonneg : 0 ≤ rr) (hrrImpl : rr ≤ carrierInProof_13) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) : ρ * (rr + 1) ^ 2 * D ≤ h * T ^ 2 / 10 ^ 10 := by
  have hΘ := b.leTransLe
  have hEInProof_7 := b.hLe_14
  have hh := b.oneLeH
  have hr2Impl : rr + 1 ≤ 2 * Θ := by linarith [b.hLe_20]
  have h1 : ρ * (rr + 1) ^ 2 ≤ 12 * Θ ^ 3 := by
    calc ρ * (rr + 1) ^ 2 ≤ (3 * Θ) * (2 * Θ) ^ 2 := by gcongr
      _ = 12 * Θ ^ 3 := by ring
  have h10Impl : Θ ^ 10 ≤ T := (b.powLeS_6 (by norm_num)).trans b.sLeT
  have h6Impl : (10 : ℝ) ^ 10 * 12 ≤ Θ ^ 6 := by
    calc (10 : ℝ) ^ 10 * 12 ≤ 100 ^ 6 := by norm_num
      _ ≤ Θ ^ 6 := by gcongr
  have h2 : 12 * Θ ^ 4 * 10 ^ 10 ≤ T ^ 2 := by
    have e : Θ ^ 10 = Θ ^ 4 * Θ ^ 6 := by ring
    have h3 : Θ ^ 10 * Θ ^ 10 ≤ T * T := mul_le_mul h10Impl h10Impl (by positivity) (by linarith [b.tEqLeSelfPowLe])
    have h4 : 12 * Θ ^ 4 * 10 ^ 10 ≤ Θ ^ 10 := by
      rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 4]
    have h5 : Θ ^ 10 ≤ Θ ^ 10 * Θ ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    nlinarith
  have h0 : 0 ≤ ρ * (rr + 1) ^ 2 := by positivity
  calc ρ * (rr + 1) ^ 2 * D ≤ 12 * Θ ^ 3 * (h * Θ) := mul_le_mul h1 hD hD0 (by positivity)
    _ = h * (12 * Θ ^ 4 * 10 ^ 10) / 10 ^ 10 := by ring
    _ ≤ h * T ^ 2 / 10 ^ 10 := by gcongr

theorem logBound_33 {z : ℝ} (hz : z ≤ carrierInProof_13) :
    z ≤ T ^ (1 / 1000 : ℝ) ∧ z + 2 * (n : ℝ) * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) := by
  rw [b.powIdentity_485]
  have hn := b.addBound_6
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hAlgebraMapNeZero : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hΘ := b.leTransLe
  have hEInProof_7 := b.hLe_14
  have h2 : Θ ^ 2 ≤ s := b.powLeS_6 (by norm_num)
  have hmarkedImpl : s ≤ s ^ 100 := b.sLePow_4 (by norm_num)
  have hn2 : 2 * (n : ℝ) * Real.log 2 ≤ 2 * carrierInProof_13 := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  constructor <;> nlinarith

theorem powBoundInProof_837 {C : ℝ} {E : ℕ} (hC : |C| ≤ K) (hE : 2 * n ≤ E) : T ^ C ≤ (2 : ℝ) ^ E := by
  refine b.powBoundInProof_127 ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hEImpl : (2 * n : ℝ) ≤ E := by exact_mod_cast hE
  have h1 : C * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by linarith [b.oneLeLog_17])
  have h2 := mul_le_mul hEImpl hl (by norm_num) (by positivity)
  linarith [b.logLeN_2]

theorem mulLePow_69 {M' z : ℝ} (hValueNonneg_63 : 0 ≤ M') (hM' : M' ≤ Θ) (hz0Impl : 0 ≤ z) (hz : z ≤ carrierInProof_13) :
    M' * z ≤ T ^ (1 / 1000 : ℝ) ∧ M' * z ≤ T ^ (1 / 2000 : ℝ) := by
  rw [b.powIdentity_485, b.powIdentity_1019]
  have h1 : M' * z ≤ Θ * Θ := mul_le_mul hM' (hz.trans b.hLe_14) hz0Impl (by linarith [b.leTransLe])
  have h2 : Θ ^ 2 ≤ s := b.powLeS_6 (by norm_num)
  have e : Θ ^ 2 = Θ * Θ := by ring
  exact ⟨by nlinarith [b.sLePow_4 (k := 100) (by norm_num)], by nlinarith [b.sLePow_4 (k := 50) (by norm_num)]⟩

end Base

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory
