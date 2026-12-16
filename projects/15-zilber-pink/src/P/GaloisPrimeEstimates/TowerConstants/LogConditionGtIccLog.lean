module
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.TowerConstants.LamNeZeroCondition
public import P.GaloisPrimeEstimates.TowerConstants.CardLeSqrt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.TowerConstants.PrimesNumberField
public import P.GaloisPrimeEstimates.TowerConstants.PrimesGtToNNReal2
public import P.GaloisPrimeEstimates.TowerConstants.LogConditionGtIccLog2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.DepTauCardDepData

set_option maxHeartbeats 800000 in
open ZeroFreeHalfPlane.DivLeDivIffOfPosRightPrimesTheory in
theorem logConditionGtIccLog (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : LamNeZeroCondition L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (g : TendstoFinsetSumCondition) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → LogCondition κ ω m ℓ S wd (2 * m) q →
      w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (matrixEqCard (2 ^ h) a (iccLog m k wd r μ i / logInProof_9 (mGe m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := cardLeSqrt L hR
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd r icc_30 hr containsSpecialLinearLog
  have isLtInProof_6 := icc_30.1
  have hreg := icc_30.powBoundAlgebraMap
  have hPlace := isLtInProof_6.powBoundAlgebraMap
  have hSBound_3 : (100 : ℝ) ≤ S := hPlace.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have realInProof_44 : (10 : ℝ) ^ 6 ≤ m := isLtInProof_6.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) realInProof_44
  have hm0 : (0 : ℝ) < m := by linarith
  have hmSImpl : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans isLtInProof_6.hPowLeS
  have hToNNReal_2 : (m : ℝ) ≤ S := by simpa using hmSImpl 1 (by omega)
  have hℓ : (200 : ℝ) ≤ ℓ := isLtInProof_6.hLe_8
  have logInProof_153 : Real.log m ≤ ℓ := (Real.log_le_log hm0 hToNNReal_2).trans isLtInProof_6.hLogBound_9
  have hPowEqLeTrans_8 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hPowIdentity_123 : (200 * ℓ) ^ (c + 50) ≤ m := isLtInProof_6.hPowLeM
  have hMem_24 : ℓ ≤ m := by
    have : 200 * ℓ ≤ (200 * ℓ) ^ (c + 50) := by
      simpa using pow_le_pow_right₀ hPowEqLeTrans_8 (show 1 ≤ c + 50 by omega)
    linarith
  have toNNRealInProof_29 : ℓ ^ (c + 3) ≤ m := by
    have h1 : ℓ ^ (c + 3) ≤ (200 * ℓ) ^ (c + 3) := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact h1.trans ((pow_le_pow_right₀ hPowEqLeTrans_8 (by omega)).trans hPowIdentity_123)
  have hPowEqBy_97 : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := pow_le_pow_right₀ hPowEqLeTrans_8 (by omega)
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have hPowEqBy_100 : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul toNNRealInProof_29 hMem_24 (by linarith) (by linarith)
  have hPowEqOneLePow_10 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have hk1Impl : (1 : ℝ) ≤ k := hPowEqOneLePow_10.trans isLtInProof_6.powLeCur
  have hSqrt_3 : 1 ≤ k := by exact_mod_cast hk1Impl
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hMulEqLeTrans_4 : (1 : ℝ) ≤ k * S := by nlinarith
  have hMulLeAdd : g.β ≤ g.expInProof_8 Lp := by
    unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11
    have h1 : 1 ≤ Real.exp (Lp * g.η) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
    have := g.hValuePos
    nlinarith
  have hLtOfLtOfLeIdentity_16 : 0 < g.expInProof_8 Lp := lt_of_lt_of_le g.hValuePos hMulLeAdd
  have hByIdentity_85 : g.β ≤ wd := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * (c + 50) + 2) := one_le_pow₀ hm1
    have h2 := isLtInProof_6.hLe_7
    nlinarith
  have hPowIdentity_91 : (k : ℝ) * ((k : ℝ) * S) ^ (c + 50) ≤ wd := isLtInProof_6.hPowBound_31.trans hByIdentity_85
  have hPowEqOneLePow_30 : (1 : ℝ) ≤ ((k : ℝ) * S) ^ (c + 50) := one_le_pow₀ hMulEqLeTrans_4
  have realInProof_119 : ((k : ℝ) * S) ^ (c + 50) ≤ wd := by nlinarith
  have hPowIdentity_133 : S ^ (c + 50) ≤ wd :=
    (pow_le_pow_left₀ hS0.le (by nlinarith) _).trans realInProof_119
  have hOneLeWd : (1 : ℝ) ≤ wd := hPowEqOneLePow_10.trans hPowIdentity_133
  have hWdPos : (0 : ℝ) < wd := by linarith
  have hPowLeWd : 4 * S ^ 47 ≤ wd := by
    have h1 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
    have h2 : S ^ 50 = S ^ 3 * S ^ 47 := by ring
    have h3 : (4 : ℝ) ≤ S ^ 3 := (by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hSBound_3 3)
    have h4 : (0 : ℝ) ≤ S ^ 47 := by positivity
    nlinarith
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S := by
    have h1 : ((m : ℝ) ^ 4) ^ 2 ≤ S := by rw [← pow_mul]; exact hmSImpl 8 (by omega)
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hMBound : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by omega)
  have hm2Impl : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  have hPowIdentity_127 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hPowIdentity_81 : (m : ℝ) ^ 2 ≤ S := hmSImpl 2 (by omega)
  have realInProof_116 : (m : ℝ) ^ 4 ≤ S := hmSImpl 4 (by omega)

  have hAle : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := isLtInProof_6.powBoundInProof_5
  have hh := addBound_104 hm1 hAle logInProof_153
  have measurableInProof_44 : (h : ℝ) ≤ 14 * m := by linarith
  have hA0Impl : (0 : ℝ) < 2 ^ h := by positivity
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  haveI : NeZero q₁ := ⟨Nat.mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (by omega))⟩
  have hPowEqHceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by exact_mod_cast hceil
  have hPowIdentity_45 : (q₁ : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by rw [hq₁]; push_cast; ring
  have hByIdentity_14 : (q : ℝ) ≤ q₁ := by
    rw [hPowIdentity_45]; exact le_mul_of_one_le_right hq0Impl.le (one_le_pow₀ hPowEqHceil)
  have logInProof_150 : Real.log q ≤ m * ℓ ^ 2 := containsSpecialLinearLog.2
  have hLogCard : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ := by
    have h1 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have := isLtInProof_6.hLogBound_9
    push_cast at h2
    linarith
  have hLogEqLogNonneg_21 : 0 ≤ Real.log (⌈S ^ 20⌉₊ : ℝ) := Real.log_nonneg hPowEqHceil
  have hLogEqLeTrans_4 : Real.log q₁ ≤ 2 * m * ℓ ^ 2 := by
    rw [hPowIdentity_45, Real.log_mul hq0Impl.ne' (by positivity), Real.log_pow]
    have h1 : ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) := by
      push_cast
      linarith [mul_le_mul hh hLogCard hLogEqLogNonneg_21 (by linarith : (0 : ℝ) ≤ 2 + 12 * ℓ)]
    have h2 : 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) ≤ m * ℓ ^ 2 := by
      have : (10 : ℝ) ^ 6 * ℓ ^ 2 ≤ m * ℓ ^ 2 := mul_le_mul_of_nonneg_right realInProof_44 (sq_nonneg _)
      nlinarith
    linarith
  have hLe_53 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hMem_24 2
  have hPowEqBy_60 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hz3 : 2 * m * ℓ ^ 2 ≤ 2 * (m : ℝ) ^ 3 := by
    calc 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hLe_53 (by positivity)
      _ = 2 * (m : ℝ) ^ 3 := by ring
  have hCoeffMemS : 2 * m * ℓ ^ 2 ≤ Real.sqrt S := hz3.trans (hPowEqBy_60.trans hsq)
  have hPowIdentity_109 : 2 * m * ℓ ^ 2 ≤ S := hz3.trans (hPowEqBy_60.trans realInProof_116)
  have hPowEqOneLePow_26 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
  have hPowEqMulLeMul_4 : (1 : ℝ) ≤ m * ℓ ^ 2 := by simpa using mul_le_mul hm1 hPowEqOneLePow_26 zero_le_one (by linarith)
  have hz1Impl : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by linarith
  have hPowIdentity_139 : m * ℓ ^ 2 ≤ S := by linarith
  have hPowEqOneLeMulOfOneLeOfOneLe_4 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hOneLeWd
  have hMulLeMulLeftIdentity : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    calc 4 * S = 4 * 1 * S := by ring
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by gcongr
  have hExpEqLeCeil : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by linarith
  have hX1 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := by
    have h2 : (4 * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) hMulLeMulLeftIdentity _
    have h3 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) :=
      pow_le_pow_right₀ hExpEqLeCeil (by omega)
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hXPos : (1 : ℝ) ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := one_le_pow₀ hExpEqLeCeil
  have realInProof_31 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ (2 * m) * S ^ 20 ≤ q := fun P hP => by
    have h1 := containsSpecialLinearLog.1 P hP
    have h2 : (0 : ℝ) ≤ (P : ℝ) ^ (2 * m) := by positivity
    calc 4 * (P : ℝ) ^ (2 * m) * S ^ 20 = (P : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hX1 h2
      _ ≤ q := h1
  have hFinrankEqMulDivCancel : (Fintype.card w.D : ℝ) ≤ ℓ := w.cardLeAlgebraMap.trans icc_30.2.2
  have hLqNonneg : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hLogEqLogNatCastNonneg_10 : 0 ≤ Real.log (q₁ : ℝ) := Real.log_natCast_nonneg q₁
  have hPowEqBy_169 : ℓ * (m * ℓ ^ 2) ≤ (m : ℝ) ^ 4 := by
    have h1 := mul_le_mul hMem_24 (mul_le_mul_of_nonneg_left hLe_53 hm0.le) (by positivity) hm0.le
    nlinarith
  have hPowEqBy_187 : 2 * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
    calc 2 * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 5 := by ring
  have hPowIdentity_367 : (m : ℝ) ^ 5 ≤ S := hmSImpl 5 (by omega)
  have hDLtQ : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul hFinrankEqMulDivCancel logInProof_150 hLqNonneg (by linarith)).trans (hPowEqBy_169.trans realInProof_116)
  have hCardEqBy_100 : (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S := by
    have h1 := mul_le_mul hFinrankEqMulDivCancel hLogEqLeTrans_4 hLogEqLogNatCastNonneg_10 (by linarith)
    linarith
  have toNNRealInProof_28 : w.MatrixPosCardBitsData ω S (2 * m) (fun _ : Fin (2 ^ h) => q) := fun _ => ⟨hDLtQ, realInProof_31⟩
  have unitInProof_3 : w.MatrixPosCardBitsData ω S (2 * m) (fun _ : Unit => q₁) :=
    fun _ => ⟨hCardEqBy_100, fun P hP => (realInProof_31 P hP).trans hByIdentity_14⟩
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := hXPos.trans isLtInProof_6.hPowLeY
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.expLeAdd]; norm_num)
  have hLogBound_41 : Real.log Y ≤ ℓ := by
    have h1 := (isLtInProof_6.thin P₀ hP₀).1
    have h2 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h1.le
    exact (Real.log_le_log (by linarith) h2).trans (isLtInProof_6.hLogLePow P₀ hP₀)
  have consValFinOne : w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ :=
    PairMemDomUpperData.SubalgebraIdealCondition.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) icc_30.2.1
  have hPowIdentity_115 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMulEqLeTrans_4 (by omega : c ≤ c + 50)) hk0Impl.le).trans hPowIdentity_91
  have hPowEqPowLePowRight_31 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y := (pow_le_pow_right₀ hExpEqLeCeil (by omega)).trans isLtInProof_6.hPowLeY
  have hper := fun B hB => sqrtBound_11 (Y := Y) (c := c) (k := k) (G := G) (r := r) (B := B) realInProof_44 hr hOneLeWd hℓ logInProof_153
    hMem_24 toNNRealInProof_29 hB hsq realInProof_116 hS1 hk0Impl hPowIdentity_115 hPowEqPowLePowRight_31 isLtInProof_6.hPowLeG_2
  have hWcImpl : ∀ B : ℕ, (((Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal : ℝ≥0) : ℝ) =
      Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B := fun B =>
    Real.coe_toNNReal _ (logNonneg_11 B)
  obtain ⟨hs1, hs2Impl⟩ := iccBound_3 realInProof_44 hr hWdPos hℓ logInProof_153
  have hcard : ((Finset.Icc 2 (mGe m)).card : ℝ) ≤ m := by
    have : (Finset.Icc 2 (mGe m)).card ≤ m := by rw [Nat.card_Icc]; unfold mGe; omega
    exact_mod_cast this
  have hPowEqRpowNonneg_2 : 910 * ℓ * m ≤ S := by
    have h1 := mul_le_mul_of_nonneg_right hMem_24 hm0.le
    have h2 := mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))
    linarith
  have hSumBoundLePow : ∑ B ∈ Finset.Icc 2 (mGe m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal : ℝ≥0) : ℝ) * (inlStrictBound B : ℝ) ≤ S := by
    simp only [hWcImpl]; linarith
  have hPowEqPowNonneg : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg (by linarith) c
  have hTeqImpl : ∑ B ∈ Finset.Icc 2 (mGe m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal : ℝ≥0) : ℝ) *
        ((inlStrictBound B : ℝ) * topLe_2 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) =
      (∑ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B *
        (inlStrictBound B : ℝ) * topLe_2 m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) := by
    simp only [hWcImpl]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hScEqLeTrans_2 : (∑ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B *
        (inlStrictBound B : ℝ) * topLe_2 m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) ≤ 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by
    have hzcImpl : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c := mul_nonneg (by positivity) hPowEqPowNonneg
    calc _ ≤ (6000 * ℓ ^ 2 * m * wd) * (2 * m * ℓ ^ 2 * ℓ ^ c) := mul_le_mul_of_nonneg_right hs1 hzcImpl
      _ = 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by ring
  have hIndepGt : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ G / 2 := by
    have s1 := mul_le_mul_of_nonneg_left hPowEqBy_100 (by positivity : (0 : ℝ) ≤ 12000 * (m : ℝ) ^ 2 * wd)
    have hB : (100 : ℝ) ≤ (m : ℝ) ^ 4 * wd ^ 3 := by
      have := mul_le_mul (show (100 : ℝ) ≤ (m : ℝ) ^ 4 by linarith) (one_le_pow₀ hOneLeWd : (1 : ℝ) ≤ wd ^ 3)
        (by norm_num) (by positivity)
      linarith
    have s2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd)
    have e1 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * ((m : ℝ) ^ 4 * wd * ((m : ℝ) ^ 4 * wd ^ 3)) := by ring
    have e2 : 12000 * (m : ℝ) ^ 2 * wd * (m : ℝ) ^ 2 = 12000 * ((m : ℝ) ^ 4 * wd) := by ring
    have hG := isLtInProof_6.hPowLeG_2
    have hClosedBallMembership : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd := by positivity
    linarith
  have hEqInProof_35 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ (c + 50) / 2 := by
    have := mul_le_mul_of_nonneg_left hPowEqBy_97 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)
    linarith
  have he₀ : ∑ B ∈ Finset.Icc 2 (mGe m),
      ((((Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (inlStrictBound B : ℝ) / S) + 1 / S) + 1 / S ≤ 9200 * (m : ℝ) ^ 2 / S := by
    simp only [hWcImpl]
    have hsplit : ∑ B ∈ Finset.Icc 2 (mGe m), (Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) *
        memIcc_3 B * (10 * (inlStrictBound B : ℝ) / S) + 1 / S) = (10 / S) * ∑ B ∈ Finset.Icc 2 (mGe m),
        Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B * (inlStrictBound B : ℝ) +
        ((Finset.Icc 2 (mGe m)).card : ℝ) * (1 / S) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsplit]
    have e1 : 10 / S * (∑ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) *
        memIcc_3 B * (inlStrictBound B : ℝ)) + ((Finset.Icc 2 (mGe m)).card : ℝ) * (1 / S) + 1 / S =
        (10 * (∑ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) *
        memIcc_3 B * (inlStrictBound B : ℝ)) + ((Finset.Icc 2 (mGe m)).card : ℝ) + 1) / S := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hS0.le
    have h1 := mul_le_mul_of_nonneg_right hMem_24 hm0.le
    linarith
  have hSqrtIdentity_11 : ((2 * m : ℕ) : ℝ) ≤ Real.sqrt S := by push_cast; linarith
  have hPrimesGtIcc : w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (mGe m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal •
          ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (topLe_2 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (inlStrictBound B)) β (fun _ => q₁)
      (∑ B ∈ Finset.Icc 2 (mGe m),
        (((Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal : ℝ≥0) : ℝ) *
          ((inlStrictBound B : ℝ) * topLe_2 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) + S ^ 30)
      (∑ B ∈ Finset.Icc 2 (mGe m),
        ((((Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal : ℝ≥0) : ℝ) *
          (10 * (inlStrictBound B : ℝ) / S) + 1 / S) + 1 / S) :=
    hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q₁ (Finset.Icc 2 (mGe m)) (fun B => topLe_2 m wd r B)
      (fun B => B + 5) inlStrictBound (fun B => (Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal)
      hreg icc_30.2.2 consValFinOne (by linarith) isLtInProof_6.hLogBound_9 isLtInProof_6.hLogBound_10 hLogBound_41 hSqrtIdentity_11
      ((pow_le_pow_right₀ hS1 (by omega)).trans isLtInProof_6.powLeCur) unitInProof_3 hz1Impl hLogEqLeTrans_4 hCoeffMemS (hcard.trans hToNNReal_2) hper hSumBoundLePow
      (by rw [hTeqImpl]; have : (0 : ℝ) < S ^ 50 := by positivity
          linarith [hPlace.2.1])
  have hfunImpl : (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (mGe m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B).toNNReal •
          ZeroFreeHalfPlane.pairIdentity_3 (ZeroFreeHalfPlane.minLam k (topLe_2 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (inlStrictBound B)) =
      fun (_ : Nat.Primes) (_ : Unit) => fun i μ => (iccLog m k wd r μ i).toNNReal := by
    funext P u i μ
    apply NNReal.coe_injective
    rw [iccEqIccLog (m := m) (k := k) (wd := wd) (r := r) i μ,
      Real.coe_toNNReal _ (iccLogNonneg m k wd r μ i)]
  rw [hfunImpl] at hPrimesGtIcc
  have hOneBound_39 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ (c + 50) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ hPowEqLeTrans_8)
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.DivLeDivIffOfPosRightPrimesTheory.primesGtToNNReal_2 hreg realInProof_44 hSqrt_3 hWdPos hr0 hq₁ toNNRealInProof_28 unitInProof_3 hAle measurableInProof_44 (hmSImpl 50 (by omega))
    (by rw [hTeqImpl]) (hScEqLeTrans_2.trans hEqInProof_35) (hScEqLeTrans_2.trans hIndepGt) hPowLeWd hOneBound_39 he₀ hPrimesGtIcc

end ZeroFreeHalfPlane.Field.QuantitativeImpl
