import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework

theorem powIdentity_50 {J : ℝ} (hJImpl : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJImpl]
  congr 1
  ring

theorem powBoundInProof_1008 {c q t w : ℝ} {a k : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) (htwImpl : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : c * q ^ a ≤ w ^ k :=
  calc c * q ^ a ≤ q * q ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = q ^ (a + 1) := by ring
    _ ≤ q ^ 200 := pow_le_pow_right₀ hq (by omega)
    _ ≤ t := ht
    _ ≤ w := htwImpl
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem powBoundInProof_1451 {q t w : ℝ} {a k : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) (htwImpl : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : q ^ a ≤ w ^ k :=
  calc q ^ a ≤ q ^ 200 := pow_le_pow_right₀ hq ha
    _ ≤ t := ht
    _ ≤ w := htwImpl
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem mulLePow_52 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) : 2 * n ≤ (2 * q) ^ 2 := by nlinarith

theorem powLeMul_31 {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

theorem powLeMul_24 {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by nlinarith

theorem powBoundInProof_530 {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

theorem powStrictBound_20 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem factorialBoundPowBound : SubmoduleConditionArithmetic_4 := by
  intro _ pb A d n S b C J t Q hP
  obtain ⟨hPowEqLeTrans_33, hlam, hSizes_3, hSizes_2, hexpImpl⟩ := pb S b C J t Q hP
  have hByIdentity_5 : (20 : ℝ) ≤ J := hP.factorialBound.powBoundInProof_9
  have hJ0Impl : 0 ≤ J := by linarith
  have hIdealEqBy : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by rw [powIdentity_50 hJ0Impl]; norm_num
  have hvImpl : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by rw [powIdentity_50 hJ0Impl]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by rw [powIdentity_50 hJ0Impl]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [powIdentity_50 hJ0Impl, ← Real.rpow_neg hJ0Impl]; norm_num
  have hValuePos_35 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [powIdentity_50 hJ0Impl]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg hJ0Impl _
  have hρ : (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg hJ0Impl _)
  have isLtInProof_6 : (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) := by rw [hP.num.ratFuncSubmodule]; exact Nat.floor_le (Real.rpow_nonneg hJ0Impl _)
  rw [hu] at hρ hSizes_2 hSizes_3
  rw [hvImpl] at isLtInProof_6
  generalize J ^ (1 / 20 : ℝ) = w at hu hvImpl hD hpi hValuePos_35 hw0 hρ isLtInProof_6 hSizes_2 hSizes_3
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hP.hLe_4
  have hq1Impl : (1 : ℝ) ≤ Q := by linarith
  have hq0Impl : (0 : ℝ) < Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := hP.hLe_6
  have ht1Impl : 1 ≤ t := by linarith
  have ht0Impl : 0 ≤ t := by linarith
  have hb : 20 ≤ b := hP.factorialBound.hBBound
  have hPowEqPowLePowRight_115 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ ht1Impl (by omega)).trans hSizes_2
  have htwImpl : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ ht1Impl (by norm_num)).trans hPowEqPowLePowRight_115
    exact (pow_le_pow_iff_left₀ ht0Impl hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := ht1Impl.trans htwImpl
  have hPosIffNeZeroIdentity : 0 < w := by linarith
  have hLamNonneg_2 : (0 : ℝ) ≤ S.lam := S.lam.2
  have hLamEqLeMulOfOneLeRight_2 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right hLamNonneg_2 (one_le_pow₀ ht1Impl)).trans hSizes_3
  have realInProof_60 : (Q : ℝ) ^ 200 ≤ J := by
    rw [hValuePos_35]; exact powBoundInProof_1451 hq1Impl le_rfl ht htwImpl hw1 (by norm_num)
  have hc₀ : S.c₀ ≤ t ^ 2 := hP.num.c₀
  have hPowerSeriesDistinct_2 : 0 ≤ S.c₀ := S.hA.nonneg
  have hcR : S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
    have h1 : t ^ 2 ≤ w ^ 10 := (pow_le_pow_left₀ ht0Impl htwImpl 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
      _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by gcongr
      _ = J := by rw [hValuePos_35]; ring
  have hη : S.η = (J ^ 2)⁻¹ := by rw [hP.num.η, inv_pow]
  have hPowEqFieldSimp_3 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring
  have hExpEqBy_60 : Real.exp (20 * -t) ≤ (J⁻¹) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexpImpl 20
  refine
    { hLe_4 := hP.hLe_4
      nStrictBound := hP.nStrictBound
      addBound_6 := hP.addBound_6
      powBoundInProof_9 := ?_
      powBoundInProof_15 := ?_
      zilberPinkHeightsIdentity := ?_
      eXImpl := ?_
      tr := ?_
      lamBinEntropy := ?_
      low := ?_
      lamBinEntropy_2 := ?_
      logBound := ?_
      arithmeticOrder := ?_
      logDetEqMax := ?_
      sizes := ?_
      subInProof := ?_
      nodes := ?_ }
  ·
    show (Q : ℝ) ^ 60 ≤ J
    exact (pow_le_pow_right₀ hq1Impl (by norm_num)).trans realInProof_60
  ·
    show (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    calc (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hq1Impl (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 20 := le_self_pow₀ ht1Impl (by norm_num)
      _ ≤ S.lam := hlam
  · obtain ⟨k1Impl, k2Impl, -, k4⟩ := hP.num.zilberPinkHeightsIdentity
    exact ⟨k1Impl, k2Impl, k4⟩
  ·
    show 0 ≤ S.eXImpl ∧ S.eXImpl * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := hP.num.eXImpl
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast hP.addBound_6
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q := Real.sqrt_le_iff.2 ⟨by positivity, mulLePow_52 hn hq1Impl⟩
    have hPowIdentity_137 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      powBoundInProof_1008 (by linarith) hq1Impl (by norm_num) ht le_rfl ht1Impl (by norm_num)
    calc S.eXImpl * (Q : ℝ) ^ 2 ≤ (√(2 * (n : ℝ)) * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ)     ^ 63) := by ring
          _ ≤ S.lam * t ^ 2 := mul_le_mul_of_nonneg_left hPowIdentity_137 hLamNonneg_2
  ·
    show S.algebraicIndependentEqZero ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    have hNodes : (Q : ℝ) ^ 60 ≤ J ^ 2 :=
      ((pow_le_pow_right₀ hq1Impl (by norm_num)).trans realInProof_60).trans (le_self_pow₀ hJ1 (by norm_num))
    refine ⟨?_, ?_⟩
    · unfold PrimesPminLogPminData.algebraicIndependentEqZero
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        powBoundInProof_1008 (by linarith) hq1Impl (by norm_num) ht htwImpl hw1 (by norm_num)
      calc 8 * (S.ratFuncSubmodule : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [hValuePos_35, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity)     (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q     : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) hNodes
  ·
    show 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have hPowEqOneLePow : 2 * (Q : ℝ) ^ 60 ≤ t ^ 1 :=
      powBoundInProof_1008 (by linarith) hq1Impl (by norm_num) ht le_rfl ht1Impl (by norm_num)
    calc 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t ^ 1 := by gcongr
      _ = w ^ 10 * t ^ 3 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ ht0Impl htwImpl 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [hValuePos_35]; ring
  ·
    show Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.ratFuncSubmodule ∧ (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.TrdegOverCondition ∧
      J ≤ J ^ 2 ∧ (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    have h3 : (Q : ℝ) ^ 60 ≤ w ^ 3 := powBoundInProof_1451 hq1Impl (by norm_num) ht htwImpl hw1 (by norm_num)
    have memComplSingletonIff_4 : (Q : ℝ) ^ 60 ≤ w ^ 18 := powBoundInProof_1451 hq1Impl (by norm_num) ht htwImpl hw1 (by norm_num)
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · rw [hP.num.ratFuncSubmodule]
      apply Nat.le_floor
      push_cast
      rw [hvImpl]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by gcongr
        _ = w ^ 5 := by ring
    · rw [hP.num.TrdegOverCondition]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by gcongr
        _ = J * J ^ 2 := by rw [hValuePos_35]; ring
        _ = J ^ 3 := by ring
    · rw [hP.num.lam]
      have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := hP.num.lam ▸ hLamEqLeMulOfOneLeRight_2
      exact_mod_cast Nat.le_floor hc
  ·
    show 0 ≤ S.lamBinEntropy_2 ∧ S.lamBinEntropy_2 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hByIdentity_2 : S.lamBinEntropy_2 = 4 * (J ^ 3 + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      unfold PrimesPminLogPminData.lamBinEntropy_2; rw [hP.num.TrdegOverCondition, hη]
    refine ⟨?_, ?_, ?_⟩
    · rw [hByIdentity_2]
      exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg hPowerSeriesDistinct_2 (sq_nonneg _)))) (by positivity)
    · rw [hByIdentity_2, div_le_iff₀ (by positivity), mul_comm (J ^ 6), hPowEqFieldSimp_3]
      have idealCondition : J ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
      calc 4 * (J ^ 3 + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ 4 * (J ^ 3 + J ^ 3) := by gcongr; exact hcR.trans idealCondition
        _ = 8 * J ^ 3 := by ring
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · rw [hη, hPowEqFieldSimp_3]
      have memComplSingletonIff : (Q : ℝ) ^ 20 ≤ J ^ 2 :=
        ((pow_le_pow_right₀ hq1Impl (by norm_num)).trans realInProof_60).trans (le_self_pow₀ hJ1 (by norm_num))
      calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by gcongr
        _ = J ^ 4 := by ring
  ·
    show (Q : ℝ) ^ 60 * J ^ 6 < S.W.card
    have hcard : J ^ 9 / 2 ≤ S.W.card := hP.num.card
    have relIndexInProof_2 : (Q : ℝ) ^ 60 ≤ J := (pow_le_pow_right₀ hq1Impl (by norm_num)).trans realInProof_60
    have h2 : 2 * J ^ 7 < J ^ 9 := by
      have hJ2 : (2 : ℝ) < J ^ 2 := powStrictBound_20 hByIdentity_5
      calc 2 * J ^ 7 < J ^ 2 * J ^ 7 := mul_lt_mul_of_pos_right hJ2 (by positivity)
        _ = J ^ 9 := by ring
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by linarith
      _ ≤ S.W.card := hcard
  ·
    show 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.memOfValuationLeOne - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have hPowEqPowBound_26 : (Q : ℝ) ^ 60 ≤ w ^ 390 := powBoundInProof_1451 hq1Impl (by norm_num) ht htwImpl hw1 (by norm_num)
      have hwne : w ≠ 0 := hPosIffNeZeroIdentity.ne'
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * ((w ^ 20)⁻¹) ^ 20 := by
            gcongr
            rw [← hValuePos_35]; exact hExpEqBy_60
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp <;> ring
    refine ⟨Real.rpow_pos_of_pos hIdealEqBy _, ?_, ?_⟩
    · refine le_trans ?_ hfin
      gcongr
      exact powLeMul_31 (by linarith)
    · refine le_trans ?_ hfin
      gcongr
      rw [hP.num.memOfValuationLeOne]
      exact powLeMul_24 hP.factorialBound.hLe_6.2.1 ht0Impl
  ·
    show 0 ≤ t ^ 2 ∧ 0 ≤ S.memOfValuationLeOne ∧ t ^ 2 + S.memOfValuationLeOne ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ insertRange_3 J t Q ∧ insertRange_3 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have h4 : t ^ 4 ≤ J := by
      rw [hValuePos_35]
      exact (pow_le_pow_left₀ ht0Impl htwImpl 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
    have addBound_7 : t ^ 2 + 11 * t ≤ t ^ 3 := powBoundInProof_530 hPowEqLeTrans_33
    refine ⟨sq_nonneg t, by rw [hP.num.memOfValuationLeOne]; linarith, ?_, le_rfl, ?_⟩
    · rw [hP.num.memOfValuationLeOne, le_div_iff₀ (by positivity)]
      have relIndexInProof_2 : (Q : ℝ) ^ 60 ≤ t := (pow_le_pow_right₀ hq1Impl (by norm_num)).trans ht
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by gcongr
        _ = t ^ 4 := by ring
        _ ≤ J := h4
    · unfold insertRange_3
      have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 1 :=
        powBoundInProof_1008 (by linarith) hq1Impl (by norm_num) ht le_rfl ht1Impl (by norm_num)
      have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 1 := by gcongr
          _ = t ^ 3 := by ring
          _ ≤ t ^ 4 := pow_le_pow_right₀ ht1Impl (by norm_num)
          _ ≤ J := h4
      linarith
  ·
    show t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 → insertRange_3 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [hP.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := hP.num.subInProof P hPW
    refine ⟨?_, p2⟩
    show (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have hLamEqDivEqMulInv : (S.lam : ℝ) ≤ J := by
      rw [hValuePos_35]; exact hLamEqLeMulOfOneLeRight_2.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hLamNonneg_2 hLamEqDivEqMulInv 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    show 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : 100 ≤ Q := hP.hLe_4
      calc 2 ≤ Q := by omega
        _ ≤ Q ^ 122 := Nat.le_self_pow (by norm_num) Q
    · apply Nat.le_floor
      push_cast
      have hValueEqZero_38 : (Q : ℝ) ^ 122 ≤ t := (pow_le_pow_right₀ hq1Impl (by norm_num)).trans ht
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Impl (by omega)
        _ ≤ w ^ 2 := hSizes_2
    · push_cast
      rw [hD, hValuePos_35]
      have depInProof_131 : (Q : ℝ) ^ 122 ≤ w ^ 15 := powBoundInProof_1451 hq1Impl (by norm_num) ht htwImpl hw1 (by norm_num)
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by gcongr
        _ = (w ^ 20) ^ 2 := by ring

end Arithmetic.E.RuleSystemTransfer
