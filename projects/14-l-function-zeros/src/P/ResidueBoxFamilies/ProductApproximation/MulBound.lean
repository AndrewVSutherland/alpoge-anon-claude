module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.SubmoduleLePow

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.ToExtBigOperatorsTheory

open ZeroFreeHalfPlane

theorem powIdentity_726 {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (a : ℝ) (ha : a = (k : ℝ) / 10 ^ 5) :
    T ^ a = (T ^ (1 / 10 ^ 5 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT, ha]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem mulBoundInProof_96 : ∀ c' : ℕ, ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e ex N : ℕ}
      {D o ε Λ : ℝ} {W : σ → ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (2 * Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ Λ → Λ ≤ Θ → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → (e : ℝ) * Real.log 2 ≤ carrierInProof_13 → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ i, 0 ≤ W i ∧ W i ≤ sc.n) →
    carrierInProof_13 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ (5 * sc.n) : ℕ) : ℝ) ∧
      ((2 ^ (5 * sc.n) : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧ 1 ≤ h * sc.T ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        h * sc.T ^ 2 / 10 ^ 9 ∧
      2 * N * ∑ _i : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      N * Λ + 2 * Θ ^ 10 ≤ Θ ^ 11 * N ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T +
          sc.T⁻¹ ≤ Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤
        N * (D - h * (∑ i, W i) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T + 2 * sc.T⁻¹ ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
  intro c'
  obtain ⟨naturalInProof_34, hce⟩ := powBoundInProof_55 20
  refine ⟨naturalInProof_34, 20, 1000, by norm_num, fun ce hLeOfMaxLeLeftIdentity => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce hLeOfMaxLeLeftIdentity
  refine ⟨max c₁ (2 * c' + 1), ?_⟩
  intro B x carrierInProof_13 Θ sc h η σ _ _ e ex N D o ε Λ W hx hS hD0 hDle hONonneg_2 hole hε0 hMulLeOfLeOneLeftIdentity hValueNonneg_23 hMulBound_48 hex logInProof_151 he hSqrtEqBy cardInProof_125 hW
  obtain ⟨-, -, intermediateFieldInProof_131, hEInProof_19, hLtOfMulLtMulLeft, -, -, -, hHTsubC, hTsubC⟩ :=
    hc₁ hx (hS.mono hx (le_max_left _ _) le_rfl le_rfl)
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hT0Impl : (0 : ℝ) ≤ sc.T := hLtOfLtOfLeIdentity.le
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hTsubC
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.step.ge
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hSqrt_7 : (100 : ℝ) ≤ carrierInProof_13 := hS.hLe_20
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hS.hLe_14
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.step.hNBound
  have hn0Impl : (0 : ℝ) ≤ sc.n := by linarith
  have hk1Impl : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hk0Impl : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have hCardEqNames : 2 * (Fintype.card σ : ℝ) ≤ Θ := by
    have := hS.step.names
    push_cast at this
    linarith
  have hValueNonneg_21 : 0 < η := hS.hValuePos_2
  have hOneBound_22 : η ≤ 1 / 10000 := hS.step.arithmeticPos
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have logInProof_166 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul listHeightLog.ne' hLtOfLtOfLeIdentity.ne'
  have hValueNonneg_49 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hUnfoldIdentity_3 : 0 ≤ Real.log h := Real.log_nonneg hh1Impl
  have hbT : Real.log (h * sc.T) ≤ carrierInProof_13 := hS.hT
  have hb0Impl : 0 ≤ Real.log (h * sc.T) := by rw [logInProof_166]; linarith
  have hc : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    have h2 : (2 * (c' : ℝ) + 1) ≤ ((max c₁ (2 * c' + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right c₁ (2 * c' + 1)
    exact (mul_le_mul_of_nonneg_right h2 hb0Impl).trans hS.hLogBound_8
  have hDivNeZeroDistinct_3 : 0 ≤ (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) := mul_nonneg (by positivity) hb0Impl
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = sc.T ^ (1 / 10 ^ 5 : ℝ) := ⟨_, rfl⟩
  rw [← hq] at hHTsubC
  have hpowImpl : ∀ (k : ℕ) (a : ℝ), a = (k : ℝ) / 10 ^ 5 → sc.T ^ a = q ^ k := fun k a ha => by
    rw [hq]; exact powIdentity_726 hT0Impl k a ha
  have hq0Impl : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg hT0Impl _
  have hPowEqLeTrans_14 : sc.T = q ^ 100000 := by
    rw [← hpowImpl 100000 1 (by norm_num), Real.rpow_one]
  have hByIdentity_39 : (10 : ℝ) ^ 40 ≤ q := by
    calc (10 : ℝ) ^ 40 = 100 ^ 20 := by norm_num
      _ ≤ Θ ^ 20 := pow_le_pow_left₀ (by norm_num) hLe_50 20
      _ ≤ q := hHTsubC
  have hq1Impl : (1 : ℝ) ≤ q := le_trans (by norm_num) hByIdentity_39
  have hCastPosIdentity : (0 : ℝ) < q := by linarith
  have hPowEqPowLeOfLeOne_3 : ∀ i j : ℕ, i ≤ j → q ^ i ≤ q ^ j := fun i j hij => pow_le_pow_right₀ hq1Impl hij
  have hPowIdentity_43 : ∀ i j : ℕ, i ≤ j → Θ ^ i ≤ Θ ^ j := fun i j hij => pow_le_pow_right₀ hOneStrictBound_2 hij
  have hLogLePow_13 : q ≤ sc.T := by rw [hPowEqLeTrans_14]; exact le_self_pow₀ hq1Impl (by norm_num)
  have hPowIdentity_712 : ∀ i : ℕ, i ≤ 20 → Θ ^ i ≤ q := fun i hi => (hPowIdentity_43 i 20 hi).trans hHTsubC
  have hSqrt_17 : Θ ≤ q := by simpa using hPowIdentity_712 1 (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ hOneStrictBound_2).trans hSqrtEqBy
  have hLogBound_45 : (N : ℝ) ≤ q ^ 50 := cardInProof_125.trans (le_of_eq (hpowImpl 50 (1 / 2000) (by norm_num)))
  have hSumBoundNonneg : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hSqrtEqSqrtLeSqrt : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have hSqrtEqBy_41 : Real.sqrt N ≤ q ^ 25 := by
    calc Real.sqrt N ≤ Real.sqrt ((q ^ 25) ^ 2) := Real.sqrt_le_sqrt (by convert hLogBound_45 using 1; ring)
      _ = q ^ 25 := Real.sqrt_sq (pow_nonneg hq0Impl _)
  have hl2Impl := Real.log_two_gt_d9
  have hLogEqLogNonneg := Real.log_two_lt_d9
  have hTY : sc.T ≤ sc.Y := intermediateFieldInProof_131.trans (hEInProof_19.trans hLtOfMulLtMulLeft)
  have hY : (2 : ℝ) ^ 25 ≤ sc.Y := by
    have : (2 : ℝ) ^ 25 ≤ q := le_trans (by norm_num) hByIdentity_39
    linarith
  have hLLeY : 25 * Real.log 2 ≤ Real.log sc.Y := by
    have := Real.log_le_log (by norm_num) hY
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hLogEqMulNonneg_19 : (sc.n : ℝ) * Real.log sc.Y ≤ carrierInProof_13 := hS.oneLeMulOfOneLeOfOneLe
  have hLogEqMulLeMulOfNonnegLeft_12 : (sc.n : ℝ) * (25 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLLeY hn0Impl
  have hNBound_8 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log sc.Y by linarith) hn0Impl
    linarith
  have hLogIdentity_135 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hex) (by linarith)
  have hE : (100 : ℝ) ≤ e * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ Real.log 2 by linarith)
    linarith
  have hE0 : (0 : ℝ) ≤ e * Real.log 2 := by linarith
  have hMulBound_42 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hEInProof_7
  have hLogIdentity_60 : (75 * sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 := by linarith
  have h7 : 7 * sc.n ≤ e := by
    have : (75 * sc.n : ℝ) ≤ e := le_of_mul_le_mul_right hLogIdentity_60 (by linarith)
    have : (7 * sc.n : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have mulNonneg_18 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
    have existsCongr := hS.hLe_3
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at existsCongr
    have hE2Impl : ((e : ℝ) * Real.log 2) ^ 2 ≤ carrierInProof_13 ^ 20 :=
      (pow_le_pow_left₀ hE0 he 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (carrierInProof_13 ^ 20)⁻¹ * carrierInProof_13 ^ 20 :=
          mul_le_mul existsCongr hE2Impl (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (by linarith) _))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (show (0 : ℝ) < carrierInProof_13 by linarith).ne')
  have hLogIdentity_210 : Real.log sc.T ≤ Θ := by rw [logInProof_166] at hbT; linarith
  have hMulEqBy_266 : 4 * Θ ≤ sc.T := by
    have : Θ ^ 2 ≤ q := hPowIdentity_712 2 (by norm_num)
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Θ by linarith) hFrameIdentity_4
    linarith
  have hsum : ∀ X : ℝ, ∑ i, h * W i * X = h * (∑ i, W i) * X := fun X => by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hSumEqSumNonneg_10 : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => (hW i).1
  have hCardEqBy_160 : ∑ i, W i ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc ∑ i, W i ≤ ∑ _i : σ, (sc.n : ℝ) := Finset.sum_le_sum fun i _ => (hW i).2
      _ = (Fintype.card σ : ℝ) * sc.n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : Real.log ((2 : ℝ) ^ (5 * sc.n)) = 5 * sc.n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hAb : 5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ 5 * sc.n := by
    have := mul_le_mul_of_nonneg_left hLogEqLogNonneg.le hn0Impl
    linarith
  have hQ : (N : ℝ) * h * ((∑ i, W i) * (5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T))) ≤
      (N : ℝ) * h * (((Fintype.card σ : ℝ) * sc.n) * (5 * sc.n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hCardEqBy_160 hAb (add_nonneg (mul_nonneg (by positivity) (by linarith)) hDivNeZeroDistinct_3)
      (by positivity)) (mul_nonneg inlInr listHeightLog.le)
  have hcard : (((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ) ≤ Θ * N := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) inlInr
  have hSupportEqMemCoe : Real.sqrt Θ ≤ Θ / 10 := by
    rw [show Θ / 10 = Real.sqrt ((Θ / 10) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    have hmarkedImpl : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hLe_50 hFrameIdentity_4
    exact Real.sqrt_le_sqrt (by rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]; linarith)
  have hNNRealEqBy : Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Θ / 10 * Real.sqrt N := by
    calc Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Real.sqrt (Θ * N) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt Θ * Real.sqrt N := Real.sqrt_mul hFrameIdentity_4 _
      _ ≤ Θ / 10 * Real.sqrt N := mul_le_mul_of_nonneg_right hSupportEqMemCoe hSumBoundNonneg
  have hX : Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T ≤
      Θ ^ 13 * Real.sqrt N / 10 := by
    calc Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T
        ≤ Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hNNRealEqBy (pow_nonneg hFrameIdentity_4 _)) hLogIdentity_210 hValueNonneg_49
            (mul_nonneg (pow_nonneg hFrameIdentity_4 _) (mul_nonneg (by linarith) hSumBoundNonneg))
      _ = Θ ^ 13 * Real.sqrt N / 10 := by ring
  have hSqrtEqMulNonneg_4 : 0 ≤ Θ ^ 13 * Real.sqrt N := mul_nonneg (pow_nonneg hFrameIdentity_4 _) hSumBoundNonneg
  have hSqrtEqBy_34 : 20 * (Θ ^ 3 * Real.sqrt N) ≤ Θ ^ 13 * Real.sqrt N := by
    have memComplSingletonIff : (20 : ℝ) ≤ Θ ^ 10 := by
      have := hPowIdentity_43 1 10 (by norm_num); simp only [pow_one] at this; linarith
    have := mul_le_mul_of_nonneg_right memComplSingletonIff (mul_nonneg (pow_nonneg hFrameIdentity_4 3) hSumBoundNonneg)
    linarith
  have hSqrtEqMulLeMul_2 : Θ ^ 13 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (hPowIdentity_712 13 (by norm_num)) hSqrtEqBy_41 hSumBoundNonneg hq0Impl
  have hSubmoduleLeH : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ sc.T := by
      rw [Real.log_mul listHeightLog.ne' (pow_pos hLtOfLtOfLeIdentity 2).ne', Real.log_pow]
      push_cast
      rw [logInProof_166] at hbT
      linarith
    calc sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left hl (pow_nonneg hT0Impl 6)
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ ≤ h := hTsubC
  refine ⟨?_, ?_, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ Real.log sc.Y by linarith) hn0Impl
    linarith
  ·
    have : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg hn0Impl (by linarith)
    linarith
  ·
    exact (hPowIdentity_43 20 25 (by norm_num)).trans hSqrtEqBy
  ·
    rw [hpowImpl 10000 (1 / 10) (by norm_num)]
    exact hLogBound_45.trans (hPowEqPowLeOfLeOne_3 50 10000 (by norm_num))
  ·
    have hTT : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [logInProof_166]; linarith
    have differentiableOnEqExp : (c' : ℝ) * Real.log sc.T ≤ sc.n * 1 := by
      have : (c' : ℝ) ≤ 2 * c' + 1 := by linarith [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]
      have := mul_le_mul this hTT hValueNonneg_49 (by positivity)
      linarith
    have isPreconnectedInProof_12 : sc.T ^ c' ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos hLtOfLtOfLeIdentity _) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
      exact differentiableOnEqExp
    have he1 : Real.exp 1 ≤ 32 / 5 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * (32 / 5) ^ sc.n :=
          mul_le_mul_of_nonneg_left (isPreconnectedInProof_12.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (5 * sc.n) := by rw [← mul_pow, pow_mul]; norm_num
  ·
    have differentiableOnEqExp : ((2 * c' : ℕ) : ℝ) * Real.log (h * sc.T) ≤ sc.n * 1 := by
      push_cast
      linarith
    have isPreconnectedInProof_12 : (h * sc.T) ^ (2 * c') ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos (mul_pos listHeightLog hLtOfLtOfLeIdentity) _) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp]
      exact differentiableOnEqExp
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c') ≤ 2 ^ (5 * sc.n) * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left (isPreconnectedInProof_12.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (7 * sc.n) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h7
  ·
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneStrictBound_2) hSqrtEqSqrtLeSqrt
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (hPowIdentity_712 3 (by norm_num)) hSqrtEqBy_41 hSumBoundNonneg hq0Impl
      _ = q ^ 26 := by ring
      _ ≤ sc.T := by rw [hPowEqLeTrans_14]; exact hPowEqPowLeOfLeOne_3 26 100000 (by norm_num)
  ·
    have hD' : D ≤ h * q := hDle.trans (mul_le_mul_of_nonneg_left hSqrt_17 listHeightLog.le)
    have transcendentalZMod : (N : ℝ) * D ≤ q ^ 50 * (h * q) := mul_le_mul hLogBound_45 hD' hD0 (pow_nonneg hq0Impl _)
    have hPowBound_96 : (1 : ℝ) ≤ q ^ 51 := one_le_pow₀ hq1Impl
    have hMulLeMulOfNonnegRightIdentity_5 : 2 * q ^ 51 ≤ q ^ 100000 := by
      calc 2 * q ^ 51 ≤ q * q ^ 51 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0Impl _)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100000 := hPowEqPowLeOfLeOne_3 52 100000 (by norm_num)
    rw [hPowEqLeTrans_14]
    calc (N : ℝ) * D + h ≤ q ^ 50 * (h * q) + h * q ^ 51 := add_le_add transcendentalZMod (le_mul_of_one_le_right listHeightLog.le hPowBound_96)
      _ = h * (2 * q ^ 51) := by ring
      _ ≤ h * q ^ 100000 := mul_le_mul_of_nonneg_left hMulLeMulOfNonnegRightIdentity_5 listHeightLog.le
  ·
    have ho' : o ≤ (q ^ 50000)⁻¹ := hole.trans (le_of_eq (by rw [Real.rpow_neg hT0Impl, hpowImpl 50000 (1 / 2) (by norm_num)]))
    have hA1 : q ^ 25 * (q ^ 50000)⁻¹ ≤ (2 * q)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hCastPosIdentity _) (by linarith)]
      calc q ^ 25 * (2 * q) = 2 * q ^ 26 := by ring
        _ ≤ q * q ^ 26 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0Impl _)
        _ = q ^ 27 := by ring
        _ ≤ 1 * q ^ 50000 := by rw [one_mul]; exact hPowEqPowLeOfLeOne_3 27 50000 (by norm_num)
    have hB1 : (q ^ 100000)⁻¹ ≤ (2 * q)⁻¹ := inv_anti₀ (by linarith) (by
      calc 2 * q ≤ q * q := mul_le_mul_of_nonneg_right (by linarith) hq0Impl
        _ = q ^ 2 := by ring
        _ ≤ q ^ 100000 := hPowEqPowLeOfLeOne_3 2 100000 (by norm_num))
    have hso : Real.sqrt N * o ≤ q ^ 25 * (q ^ 50000)⁻¹ := mul_le_mul hSqrtEqBy_41 ho' hONonneg_2 (pow_nonneg hq0Impl _)
    have hMulEqValuation : (2 * q)⁻¹ + (2 * q)⁻¹ = q⁻¹ := by
      rw [← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have hPowEqInvAnti_3 : q⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (hPowIdentity_712 10 (by norm_num))
    rw [one_div, hPowEqLeTrans_14]
    linarith
  ·
    linarith
  ·
    exact one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  ·
    rw [Fintype.card_sum]
    have h3 : 3 * (q * q ^ 25) ≤ sc.T := by
      rw [hPowEqLeTrans_14]
      calc 3 * (q * q ^ 25) ≤ q * (q * q ^ 25) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hq0Impl (pow_nonneg hq0Impl _))
        _ = q ^ 27 := by ring
        _ ≤ q ^ 100000 := hPowEqPowLeOfLeOne_3 27 100000 (by norm_num)
    linarith
  ·
    have hPowEqBy_706 : (N : ℝ) * Θ ^ 4 ≤ q ^ 51 := by
      have := mul_le_mul hLogBound_45 (hPowIdentity_712 4 (by norm_num)) (pow_nonneg hFrameIdentity_4 _) (pow_nonneg hq0Impl _)
      calc (N : ℝ) * Θ ^ 4 ≤ q ^ 50 * q := this
        _ = q ^ 51 := by ring
    have hPowEqLeTrans_45 : (10 : ℝ) ^ 11 * q ^ 51 ≤ sc.T ^ 2 := by
      rw [hPowEqLeTrans_14]
      calc (10 : ℝ) ^ 11 * q ^ 51 ≤ q * q ^ 51 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hByIdentity_39) (pow_nonneg hq0Impl _)
        _ = q ^ 52 := by ring
        _ ≤ (q ^ 100000) ^ 2 := by rw [← pow_mul]; exact hPowEqPowLeOfLeOne_3 _ _ (by norm_num)
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact MulLeOfLeOneLeftAddNonnegTheory.powBoundInProof_858 hN1 listHeightLog hDle hOneStrictBound_2 hk0Impl hCardEqNames hn0Impl hNBound_8 hSumEqSumNonneg_10 hE hMulBound_42 hε0 hMulLeOfLeOneLeftIdentity hValueNonneg_21.le hOneBound_22 hQ hPowEqBy_706 hPowEqLeTrans_45
  ·
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hpowImpl 100 (1 / 1000) (by norm_num)]
    push_cast
    rw [Real.log_pow]
    have hAddLeLog : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ q :=
      (mul_le_mul (by linarith) hMulBound_42 hE0 hFrameIdentity_4).trans (by simpa [sq] using hPowIdentity_712 2 (by norm_num))
    have integerInProof_15 : (N : ℝ) * ((Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2)) ≤ q ^ 50 * q :=
      mul_le_mul hLogBound_45 hAddLeLog (mul_nonneg hk0Impl hE0) (pow_nonneg hq0Impl _)
    have hMulLeMulOfNonnegRightIdentity_5 : 2 * (q ^ 50 * q) ≤ q ^ 100 := by
      calc 2 * (q ^ 50 * q) ≤ q * (q ^ 50 * q) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg hq0Impl _) hq0Impl)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100 := hPowEqPowLeOfLeOne_3 52 100 (by norm_num)
    linarith
  ·
    have g1 : (N : ℝ) * Λ ≤ N * Θ := mul_le_mul_of_nonneg_left hMulBound_48 inlInr
    have g2 : 2 * Θ ^ 10 ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hFrameIdentity_4 _)
    have continuousLinearMapInProof : Θ ^ 11 ≤ Θ ^ 25 := hPowIdentity_43 11 25 (by norm_num)
    have subgroupInProof_2 : (N : ℝ) ≤ N * Θ := le_mul_of_one_le_right inlInr hOneStrictBound_2
    have decayLog : 2 * Θ ≤ Θ ^ 11 := by
      have : Θ ^ 2 ≤ Θ ^ 11 := hPowIdentity_43 2 11 (by norm_num)
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Θ by linarith) hFrameIdentity_4
      linarith
    have liftExistsNatGe : (N : ℝ) * (2 * Θ) ≤ N * Θ ^ 11 := mul_le_mul_of_nonneg_left decayLog inlInr
    have impLieMem : Θ * Θ ^ 10 = Θ ^ 11 := by ring
    linarith
  ·
    rw [Fintype.card_sum]
    have hTi : sc.T⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos coefficientNormInProof
    have hPowIdentity_722 : Θ ≤ Θ ^ 13 := by simpa using hPowIdentity_43 1 13 (by norm_num)
    have hSBound_11 : Θ ^ 13 ≤ Θ ^ 13 * Real.sqrt N := le_mul_of_one_le_right (pow_nonneg hFrameIdentity_4 _) hSqrtEqSqrtLeSqrt
    linarith
  ·
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact MulLeOfLeOneLeftAddNonnegTheory.submoduleLePow_11 hN1 listHeightLog hk1Impl (by linarith) hε0 hE mulNonneg_18 hQ hSubmoduleLeH
  ·
    rw [Real.rpow_neg hT0Impl, hpowImpl 90000 (9 / 10) (by norm_num), one_div, div_eq_mul_inv]
    have h5 : 5 * (q ^ 100000)⁻¹ ≤ (q ^ 90000)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hCastPosIdentity _) (pow_pos hCastPosIdentity _)]
      calc 5 * q ^ 90000 ≤ q * q ^ 90000 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0Impl _)
        _ = q ^ 90001 := by ring
        _ ≤ 1 * q ^ 100000 := by rw [one_mul]; exact hPowEqPowLeOfLeOne_3 _ _ (by norm_num)
    have hTi : sc.T⁻¹ = (q ^ 100000)⁻¹ := by rw [hPowEqLeTrans_14]
    linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.ToExtBigOperatorsTheory
