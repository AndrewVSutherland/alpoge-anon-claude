module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.LogBound4
public import P.ResidueBoxFamilies.RationalPointProperty.LogBound3
public import P.ResidueBoxFamilies.RationalPointProperty.SubringLeExp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

set_option maxHeartbeats 800000 in
theorem choice : ∀ realInProof_101 : ℝ, 0 < realInProof_101 → ∀ PosLinMonLinData : ℝ, ∃ C addSubgroupLam : ℝ, PosLinMonLinData ≤ C ∧
    ∀ ϑ h₀ a : ℝ, 0 < ϑ → 0 < h₀ → ∀ C₁ K c₀ : ℕ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧
    ∀ ce : ℕ, 20 ≤ ce → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (PosLinMonLinData + 2 * realInProof_101) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
    ∃ (Θ : ℝ) (kl hMap subringInProof_13 R W : ℕ),
      InjectiveMulVecCondition ce C₁ c₀ B x sc h η ((n : ℝ) ^ (-realInProof_101)) Θ n ⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ kl hMap subringInProof_13 R ∧
      x ≤ Θ ∧ (R : ℝ) ≤ toNNRealInProof_12 h * Θ ^ (C₁ + 1) ∧ Real.log subringInProof_13 ≤ addSubgroupLam * n * Real.log n ∧
      ((C₁ : ℝ) / (n : ℝ) ^ (-realInProof_101)) ^ n * sc.T ^ c₀ ≤ ((2 ^ eq₁ : ℕ) : ℝ) ∧
      ((2 ^ eq₁ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq : ℕ) : ℝ) ∧
      ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ W ∧
      (W : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * sc.T ^ c₀ ≤ subringInProof_13 ∧
      (subringInProof_13 : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
        Real.exp (3 * sc.n * Real.log sc.Y) ∧
      Θ ^ (2 * K) ≤ N ∧ (N : ℝ) ≤ Θ ^ (2 * K + 1) := by
  intro realInProof_101 hValueNonneg_48 PosLinMonLinData
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |PosLinMonLinData| + 2 * realInProof_101 + 4 := ⟨_, rfl⟩
  have hA0Impl : 0 ≤ A := by rw [hA]; linarith [abs_nonneg PosLinMonLinData]
  refine ⟨A + 3, A + 7, by rw [hA]; linarith [le_abs_self PosLinMonLinData], ?_⟩
  intro ϑ h₀ a hValuePos_4 hh₀ C₁ K c₀
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = |a| + 2 * realInProof_101 + 3 := ⟨_, rfl⟩
  have hAbsNonnegIdentity_10 : 3 ≤ a₁ := by rw [ha₁]; linarith [abs_nonneg a]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈realInProof_101⌉₊ + 2000 :=
    ⟨_, rfl⟩
  obtain ⟨hc1, hca, realInProof_113, hCNotMemAdjoin, hMaxEqLeMaxRight_9, hCBound_8⟩ := RpowAddOneRpowTwoTheory.addBound_329 hValueNonneg_48 hA0Impl hAbsNonnegIdentity_10 hc
  refine ⟨a₁ * (2 * K + 1), c, hCBound_8, ?_⟩
  intro ce hce B
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have frameInProof_19 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have q1Impl : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  have q2Impl : 0 ≤ 8 * (C₁ : ℝ) * (2 * realInProof_101 + 2) := by positivity
  have q3Impl : 0 ≤ 8 * ((c₀ : ℝ) + 10) * |B| / ϑ := by positivity
  have q4Impl : 0 ≤ 8 * |Real.log C₁| := by positivity
  have q5 : 0 ≤ Real.log 10 / realInProof_101 := div_nonneg frameInProof_19.le hValueNonneg_48.le
  have q6 : 0 ≤ (A + 5) * Real.log 2 := mul_nonneg (by linarith) hL2.le
  have hSubmoduleIdentity_4 : 0 ≤ |B| := abs_nonneg B
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |B| + realInProof_101 + C₁ + (A + 7) + 8 * (C₁ : ℝ) * (2 * realInProof_101 + 2) +
      8 * ((c₀ : ℝ) + 10) * |B| / ϑ + 8 * |Real.log C₁| + Real.log 10 / realInProof_101 + (A + 5) * Real.log 2 + 10 :=
    ⟨_, rfl⟩
  have extInProof_2 : |B| ≤ M := by rw [hM]; linarith
  have hMBound_17 : realInProof_101 ≤ M := by rw [hM]; linarith
  have hRpowNatCast_5 : (C₁ : ℝ) ≤ M := by rw [hM]; linarith
  have hCoeffEqMulPos : A + 7 ≤ M := by rw [hM]; linarith
  have hAddIdentity_257 : 8 * (C₁ : ℝ) * (2 * realInProof_101 + 2) ≤ M := by rw [hM]; linarith
  have hAddIdentity_399 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ M := by rw [hM]; linarith
  have hLogIdentity_379 : 8 * |Real.log C₁| ≤ M := by rw [hM]; linarith
  have hLogIdentity_371 : Real.log 10 / realInProof_101 ≤ M := by rw [hM]; linarith
  have hLogIdentity_354 : (A + 5) * Real.log 2 ≤ M := by rw [hM]; linarith
  have hPowEqPowLePowLeft_9 : 10 ≤ M := by rw [hM]; linarith
  clear q2Impl q3Impl q4Impl q5 q6 hM
  obtain ⟨x₀, hx₀⟩ := IsLittleOLogRpowAtTopTendstoRpowTheory.logBound_233 h₀ ϑ M hh₀ hValuePos_4
  refine ⟨x₀, fun x hx η hOneBound_22 hLe_52 n hn1 hn2 => ?_⟩
  obtain ⟨e1, e2, e3Impl, e4, e5, e6⟩ := hx₀ x hx
  have hLeTransIdentity_6 : (100 : ℝ) ≤ x :=
    ((by norm_num : (100 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans e1
  have hbig : (10 : ℝ) ^ 5000 ≤ x ∨ False := Or.inl e1
  clear e1 hx₀
  obtain ⟨hOneLeLog, hAevalEqZero⟩ := RpowAddOneRpowTwoTheory.oneLeLog_26 hLeTransIdentity_6 hPowEqPowLePowLeft_9 e5
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hSubalgebraEqLeTrans_3 : (16 : ℝ) ≤ x := by linarith
  have hLogEqLogNonneg_67 : 0 ≤ Real.log x := by linarith
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  obtain ⟨hn0Impl, hNLeAdd, hnx, hOneLeLog_2, hRpowNatCast_7, hRpowNatCast_6⟩ := RpowAddOneRpowTwoTheory.logStrictBound_8 hValuePos_4 hx1 hn1 hn2 e3Impl e4
  obtain ⟨hMulEqMulInvCancel, hε0, hLogIdentity_49, hLe_85, hMulLeOfLeOneLeftIdentity⟩ := RpowAddOneRpowTwoTheory.powEqLog_4 hValueNonneg_48 hn0Impl (hLogIdentity_371.trans hRpowNatCast_7)
  set ε : ℝ := (n : ℝ) ^ (-realInProof_101) with hε
  have hLogIdentity_238 : 1 ≤ Real.log n := by linarith
  have hPowBound_109 : ε⁻¹ ≤ x ^ realInProof_101 := by rw [hMulEqMulInvCancel]; exact Real.rpow_le_rpow hn0Impl.le hnx hValueNonneg_48.le
  obtain ⟨hOneStrictBound_3, hLogBound_126, hMulEqAdd_3⟩ := RpowAddOneRpowTwoTheory.logBound_149 hn0Impl hε0 hLe_85 hLogIdentity_49 hLogIdentity_238 hSubalgebraEqLeTrans_3 hPowBound_109
  set κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊ with hκ
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = x ^ a₁ := ⟨_, rfl⟩
  have hXBound : x ≤ Θ := by rw [hΘ]; simpa using hrp (show (1 : ℝ) ≤ a₁ by linarith)
  have hPowEqRpowTwo : x ^ 2 ≤ Θ := by rw [hΘ, ← Real.rpow_two]; exact hrp (by linarith)
  have hLe_51 : (κ : ℝ) ≤ Θ := hMulEqAdd_3.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have hLe_78 : ε⁻¹ ≤ Θ := hPowBound_109.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have hNBound_8 : (n : ℝ) ≤ Θ := hnx.trans hXBound
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (n : ℝ) * Real.log n := ⟨_, rfl⟩
  have hValueNonneg_25 : 0 ≤ ℓ := by rw [hℓ]; exact mul_nonneg hn0Impl.le (by linarith)
  have hLogEqLeMulOfOneLeLeft_2 : Real.log n ≤ ℓ := by rw [hℓ]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have rpowAddOne : (A + 5) * Real.log 2 ≤ ℓ := by linarith
  have hLogEqMulLeMulOfNonnegLeft_5 : ℓ ≤ n * Real.log x := by rw [hℓ]; exact mul_le_mul_of_nonneg_left hRpowNatCast_6 hn0Impl.le
  have hLogEqMulLeMulOfNonnegLeft_9 : n * (ϑ * Real.log x) ≤ ℓ := by rw [hℓ]; exact mul_le_mul_of_nonneg_left hOneLeLog_2 hn0Impl.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌈ℓ / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨hu1, hu2⟩ := RpowAddOneRpowTwoTheory.logBound_363 hValueNonneg_25
  rw [← hu] at hu1 hu2
  obtain ⟨k₁, hk⟩ : ∃ k₁ : ℕ, k₁ = ⌈A⌉₊ := ⟨_, rfl⟩
  have hk1Impl : A ≤ k₁ := by rw [hk]; exact Nat.le_ceil A
  have hk2Impl : (k₁ : ℝ) ≤ A + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one hA0Impl).le
  have hLogIdentity_218 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have hPowBound_100 : 1 ≤ Θ ^ (2 * K) := one_le_pow₀ (by linarith)
  have hNle : (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Θ ^ (2 * K))).le
    have h2 : Θ ^ (2 * K) * 2 ≤ Θ ^ (2 * K) * Θ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ]
    linarith
  refine ⟨⌈Θ ^ (2 * K)⌉₊, k₁ * u + u, k₁ * u, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌈Θ ^ (2 * K)⌉₊ := hPowBound_100.trans (Nat.le_ceil _)
    exact_mod_cast this
  · calc (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := hNle
      _ = x ^ (a₁ * (2 * K + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        push_cast
        ring_nf
  · have e : (PosLinMonLinData + 2 * realInProof_101) * n * Real.log n = (PosLinMonLinData + 2 * realInProof_101) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul hk1Impl hu1 hValueNonneg_25 (Nat.cast_nonneg _)
    have h2 : (PosLinMonLinData + 2 * realInProof_101) * ℓ ≤ A * ℓ :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith [le_abs_self PosLinMonLinData])              hValueNonneg_25
    push_cast
    linarith
  · have e : (A + 3) * n * Real.log n = (A + 3) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : ((k₁ : ℝ) + 1) * (u * Real.log 2) ≤ (A + 2) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 hLogIdentity_218 (by linarith)
    push_cast
    linarith
  intro sc h hS hs1 hs2Impl
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  obtain ⟨coefficientNormInProof, hxTImpl, intermediateFieldInProof_131, hMulEqOneLeMulOfOneLeOfOneLe, hCoefficientNorm_11, hCoefficientNorm_16, hLogBound_47, hCoefficientNorm_15, hCoefficientNorm_10⟩ := RpowAddOneThinTheory.oneLeLog_19 hx1 hc0 hS
  have listHeightLog : 0 < h := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogEqLogNonneg_105 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hMulEqOneLeMulOfOneLeOfOneLe
  have hLogEqLogNonneg_62 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hOneBound_22
  have hLe_62 : η ≤ 1 / 50 := hLe_52.trans e2
  have hPowBound_98 : η⁻¹ ≤ x ^ |a| := by
    have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hOneBound_22
    rw [Real.rpow_neg hx0.le, inv_inv] at h1
    exact h1.trans (hrp (le_abs_self a))
  have hLogEqMulNonneg_29 : 0 ≤ Real.log ε⁻¹ := by rw [hLogIdentity_49]; exact mul_nonneg hValueNonneg_48.le (by linarith)
  have hLogEqMulLeMulOfNonnegLeft_7 : Real.log ε⁻¹ ≤ realInProof_101 * Real.log x := by rw [hLogIdentity_49]; exact mul_le_mul_of_nonneg_left hRpowNatCast_6 hValueNonneg_48.le
  obtain ⟨hCardEqBy_6, hArithmeticActionMemSubmodule, hHIdentity⟩ := RpowAddOneThinTheory.logBound_199 hS listHeightLog hValueNonneg_21 hLe_62 hSubalgebraEqLeTrans_3 hOneLeLog hValueNonneg_48 hMBound_17 e5 hPowBound_98 hLogEqMulNonneg_29 hLogEqMulLeMulOfNonnegLeft_7
    hCBound_8 realInProof_113 (by rw [ha₁] at hMaxEqLeMaxRight_9; linarith)
  have hordle : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hLogEqLogNonneg_67
  have hMBound_8 : |B| * Real.log x ≤ M * Real.log x := mul_le_mul_of_nonneg_right extInProof_2 hLogEqLogNonneg_67
  have hLogIdentity_330 : Real.log sc.Y ≤ M * Real.log x := by linarith [hS.hLogBound_5]
  have hLogEqLeMulOfOneLeLeft : Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) := le_mul_of_one_le_left hLogEqLogNonneg_105 (by linarith)
  have hLogIdentity_251 : Real.log (h * sc.T) ≤ |B| * Real.log x := by linarith [hS.hLogBound_5]
  have hLogEqBy_237 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ℓ / 8 := by
    have h1 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ n := hAddIdentity_399.trans hNLeAdd
    rw [div_le_iff₀ hValuePos_4] at h1
    have h2 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ((c₀ : ℝ) + 10) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left (hLogBound_47.trans hLogIdentity_251) (by positivity)
    have h3 : 8 * ((c₀ : ℝ) + 10) * |B| * Real.log x ≤ n * ϑ * Real.log x := mul_le_mul_of_nonneg_right h1 hLogEqLogNonneg_67
    linarith
  have hRpowNatCast_2 : (C₁ : ℝ) ≤ n := hRpowNatCast_5.trans hNLeAdd
  have hLogEqBy_189 : (C₁ : ℝ) * Real.log (κ * n) ≤ ℓ / 8 := by
    have h1 : 8 * (C₁ : ℝ) * (2 * realInProof_101 + 2) ≤ n := hAddIdentity_257.trans hNLeAdd
    have h2 : (C₁ : ℝ) * Real.log (κ * n) ≤ C₁ * ((2 * realInProof_101 + 2) * Real.log n) := mul_le_mul_of_nonneg_left hLogBound_126 q1Impl
    have h3 : 8 * (C₁ : ℝ) * (2 * realInProof_101 + 2) * Real.log n ≤ n * Real.log n :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hℓ]
    linarith
  have hExpEqBy_78 : (C₁ : ℝ) ≤ Real.exp (Real.log n / 8) := by
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have hC0Impl : (0 : ℝ) < C₁ := by exact_mod_cast h0
      refine RpowAddOneRpowTwoTheory.yLeExp             hC0Impl ?_
      have := le_abs_self (Real.log C₁)
      linarith
  have hE1 : (C₁ : ℝ) ^ n ≤ Real.exp (ℓ / 8) := by
    calc (C₁ : ℝ) ^ n ≤ Real.exp (Real.log n / 8) ^ n := pow_le_pow_left₀ q1Impl hExpEqBy_78 n
      _ = Real.exp (ℓ / 8) := by rw [← Real.exp_nat_mul, hℓ]; congr 1; ring
  have hE2Impl : ((κ : ℝ) * n) ^ C₁ ≤ Real.exp (ℓ / 8) :=
    RpowAddOneRpowTwoTheory.powLeExp_2 (by positivity) (by linarith) hLogEqBy_189
  have hMap_3 : sc.T ^ c₀ ≤ Real.exp (ℓ / 8) := RpowAddOneRpowTwoTheory.powLeExp_2 hT0Impl.le (by linarith) (by linarith)
  have hMap_7 : sc.T ^ 10 ≤ Real.exp (ℓ / 8) :=
    RpowAddOneRpowTwoTheory.powLeExp_2 hT0Impl.le (by linarith)
      (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c₀) hLogEqLogNonneg_62])
  have fullCondition : ∀ k : ℕ, ((C₁ : ℝ) / ε) ^ k ≤ Real.exp (k * ((1 + realInProof_101) * Real.log n)) := by
    intro k
    refine RpowAddOneRpowTwoTheory.powLeExp_2 (div_nonneg q1Impl hε0.le)
      (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by linarith) (by linarith))) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, Real.log_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · have hC0Impl : (0 : ℝ) < C₁ := by exact_mod_cast h0
      rw [div_eq_mul_inv, Real.log_mul   hC0Impl.ne' (inv_pos.2 hε0).ne', hLogIdentity_49]
      have := Real.log_le_log hC0Impl hRpowNatCast_2
      linarith
  have hExpEqFullCondition : ((C₁ : ℝ) / ε) ^ n ≤ Real.exp ((1 + realInProof_101) * ℓ) := (fullCondition n).trans_eq (by rw [hℓ]; ring_nf)
  have hExpIdentity_101 : ((C₁ : ℝ) / ε) ^ (2 * n) ≤ Real.exp ((2 + 2 * realInProof_101) * ℓ) :=
    (fullCondition (2 * n)).trans_eq (by rw [hℓ]; push_cast; ring_nf)
  obtain ⟨hLogEqBy_118, hLogBound, hExpEqLeCeil_3, hc4Impl, complexInProof_9, hc6Impl, hc7⟩ := RpowAddOneThinTheory.logBound_13 hA hValueNonneg_48 hValueNonneg_25 rpowAddOne hk1Impl hk2Impl hu1 hu2 hExpEqFullCondition hExpIdentity_101
    hE1 hE2Impl hMap_3 hMap_7 (pow_nonneg (div_nonneg q1Impl hε0.le) _) (by positivity) (by positivity) (pow_nonneg hT0Impl.le _)
  have hLogEqBy_316 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ (A + 7) * n * Real.log n := by
    rw [hLogBound, Real.log_exp, show (A + 7) * n * Real.log n = (A + 7) * ℓ by rw [hℓ]; ring]
    exact hLogEqBy_118
  have hLogEqBy_264 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ Θ := by
    rw [hLogBound, Real.log_exp]
    have h1 : (A + 7) * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right hCoeffEqMulPos hValueNonneg_25
    have h2 : ℓ ≤ x * Real.log x := hLogEqMulLeMulOfNonnegLeft_5.trans (mul_le_mul_of_nonneg_right hnx hLogEqLogNonneg_67)
    have h3 : M * ℓ ≤ M * (x * Real.log x) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 0 ≤ M * Real.log x := mul_nonneg (by linarith) hLogEqLogNonneg_67
    linarith
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ 2 :=
    (mul_le_mul hCoefficientNorm_10 hLogIdentity_330 hCoefficientNorm_11 (by linarith)).trans e6
  have hPowEqPowLePowRight_4 : x ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hPowEqRpowNatCast : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.tEqLeSelfPowLe
    have h1 : (x ^ (c : ℝ)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le hPowEqRpowNatCast (by norm_num)
    rw [← Real.rpow_mul hx0.le] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_two]
    exact hrp (by linarith)
  have hTe : sc.e ≤ sc.T ^ (-20 : ℝ) := by
    rw [hS.fderivEqElim, Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hce)
  have hPowLeT : Θ ^ c₀ ≤ sc.T := by
    have hPowEqRpowNatCast : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.tEqLeSelfPowLe
    rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact (hrp hca).trans hPowEqRpowNatCast
  have hϖ : (toNNRealInProof_12 h : ℝ) = 2 / 5 * h := by rw [toNNRealInProof_12, Real.coe_toNNReal _ (by linarith)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(toNNRealInProof_12 h : ℝ) * Θ ^ C₁⌉₊ := ⟨_, rfl⟩
  have factorialInProof_189 : (R : ℝ) ≤ (toNNRealInProof_12 h : ℝ) * Θ ^ (C₁ + 1) := by
    have hPowEqLeSelfPow_13 : 1 ≤ Θ ^ C₁ := one_le_pow₀ (by linarith)
    have hy : 1 ≤ (toNNRealInProof_12 h : ℝ) * Θ ^ C₁ := by
      rw [hϖ]
      have : (1 : ℝ) ≤ 2 / 5 * h := by linarith [sc.tEqLeSelfPowLe]
      exact one_le_mul_of_one_le_of_one_le this hPowEqLeSelfPow_13
    have h1 : (R : ℝ) ≤ (toNNRealInProof_12 h : ℝ) * Θ ^ C₁ + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (toNNRealInProof_12 h : ℝ) * Θ ^ C₁ * 2 ≤ (toNNRealInProof_12 h : ℝ) * Θ ^ C₁ * Θ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ, ← mul_assoc]
    linarith
  have hPowEqOne_4 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) := by
    have hModularFormEqBy : (h * sc.T) ^ c₀ ≤ Real.exp (Real.log sc.Y) :=
      RpowAddOneRpowTwoTheory.powLeExp_2 (by linarith) hCoefficientNorm_11
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hCBound_8) hLogEqLogNonneg_105).trans hCoefficientNorm_16)
    have hStarIdentity_2 : (A + 8) * Real.log x ≤ Real.log sc.Y := by
      have h1 := mul_le_mul_of_nonneg_right hCNotMemAdjoin hLogEqLogNonneg_67
      linarith
    have hsn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
    have k1Impl : (A + 8) * ℓ ≤ (A + 8) * (n * Real.log x) := mul_le_mul_of_nonneg_left hLogEqMulLeMulOfNonnegLeft_5 (by linarith)
    have k2Impl : n * ((A + 8) * Real.log x) ≤ n * Real.log sc.Y := mul_le_mul_of_nonneg_left hStarIdentity_2 hn0Impl.le
    have k3 : (n : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) hCoefficientNorm_11
    have hExpEqBy_66 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ≤ Real.exp ((A + 7) * ℓ) := by
      rw [hLogBound]; exact Real.exp_le_exp.2 hLogEqBy_118
    exact RpowAddOneThinTheory.subringLeExp hA0Impl hValueNonneg_25 hExpEqBy_66 hE1 hE2Impl hModularFormEqBy (by positivity) (by positivity)
      (pow_nonneg (by linarith) _) (by linarith) (le_mul_of_one_le_left hCoefficientNorm_11 hsn)
  have hLogInProof_2 : InjectiveMulVecCondition ce C₁ c₀ B x sc h η ε Θ n κ ⌈Real.log ε⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊
      (2 ^ (k₁ * u + u + 2 * u)) R :=
    { isDedekindDomainNeIsIntegral := ArtinLSeries.CutOutInWeightImpl.PostCarrier.leTransMaxBound hx1 hCBound_8 hS
      hh := listHeightLog
      hη := hValueNonneg_21
      existsCongr := hLe_62
      wide := hCardEqBy_6
      hExistsCongrBound := hHIdentity
      subfieldIdentity_2 := by
        unfold ResidueFamilyEstimates.TendstoNhdsCondition
        exact ⟨hbig.elim (fun h5 => h5.trans hxTImpl) False.elim, logInProof_151.trans hPowEqPowLePowRight_4, hTe⟩
      hExistsCongrBound_2 := hArithmeticActionMemSubmodule
      hLe_33 := by
        have : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
        omega
      ε_pos := hε0
      cardDepLe := hMulLeOfLeOneLeftIdentity
      hPowIdentity := rfl
      m_pos := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      natAbsLeSubgroup := hs1
      realInProof_9 := hNBound_8
      realInProof_13 := hLe_51
      hLe_39 := hLe_78
      hLogBound_28 := by linarith
      leTransLe := by linarith
      hPowBound_11 := hPowLeT
      realInProof_20 := by linarith
      hLogBound_18 := logInProof_151.trans hPowEqRpowTwo
      hLogBound_11 := by linarith
      hLe_37 := hPowBound_98.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith))
      hLogIdentity := rfl
      finCasesEq := rfl
      posCardLe := hExpEqLeCeil_3
      expBound_3 := hLogEqBy_264
      hMulBound_2 := by rw [hR]; exact Nat.le_ceil _ }
  exact ⟨Θ, ⌈Real.log ε⁻¹ / η⌉₊, ⌈Real.log 2 / η⌉₊, 2 ^ (k₁ * u + u + 2 * u), R, 2 ^ (k₁ * u + u + u), hLogInProof_2,
    hXBound, factorialInProof_189, hLogEqBy_316, hc4Impl, complexInProof_9, hc6Impl, hc7, hPowEqOne_4, Nat.le_ceil _, hNle⟩

end ArtinLSeries.Base
