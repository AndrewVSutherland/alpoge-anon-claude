module
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProfileRealization.PowGtMin
public import P.GaloisPrimeEstimates.TowerConstants.PrimesNumberField
public import P.GaloisPrimeEstimates.TowerConstants.SqrtBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
namespace DivLeDivIffOfPosRightPrimesTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.DepTauCardDepData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem primesGtToNNReal_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} {β : L ≃ₐ[ℚ] L} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) (realInProof_44 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k)
    (hWdPos : 0 < wd) (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (toNNRealInProof_28 : w.MatrixPosCardBitsData ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (unitInProof_3 : w.MatrixPosCardBitsData ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (measurableInProof_44 : (h : ℝ) ≤ 14 * m) (hmSImpl : (m : ℝ) ^ 50 ≤ S)
    (memSpanPair : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (hIndepGt : T ≤ G / 2)
    (hPowLeWd : 4 * S ^ 47 ≤ wd) (hOneBound_39 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (unitInProof_2 : w.SrcCompatAevalIffTgtData ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (iccLog m k wd r μ i).toNNReal) β (fun _ => q₁)
      H₀ e₀) :
    w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (matrixEqCard (2 ^ h) a (iccLog m k wd r μ i / logInProof_9 (mGe m))).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) realInProof_44
  have hm0 : (0 : ℝ) < m := by linarith
  have hPowEqLeTrans_28 : S ^ 50 ≤ G := hreg.1.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans hmSImpl
  have hToNNReal_2 : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := ZeroFreeHalfPlane.DivLeDivIffOfPosRightPrimesTheory.hmUnfoldLe realInProof_44
  have hmw : (12 : ℝ) ≤ memIcc (mGe m) ∧ (memIcc (mGe m) : ℝ) ≤ m := by
    have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at realInProof_44 ⊢; linarith)
    unfold memIcc
    constructor
    · exact_mod_cast (show 12 ≤ 4 * (mGe m + 1) by omega)
    · exact_mod_cast (show 4 * (mGe m + 1) ≤ m by unfold mGe; omega)
  have hOneStrictBound_2 : 1 ≤ logInProof_9 (mGe m) := by
    unfold logInProof_9
    have h1 : Real.log 2 ≤ Real.log (memIcc (mGe m) : ℝ) := Real.log_le_log (by norm_num) (by linarith [hmw.1])
    have := Real.log_two_gt_d9
    linarith
  have hSBound_6 : logInProof_9 (mGe m) ≤ S := by
    unfold logInProof_9
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < memIcc (mGe m) by linarith [hmw.1])
    have h2 : 6 * (m : ℝ) ≤ S := by
      have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
      linarith [hmp 2 (by norm_num)]
    linarith [hmw.2]
  have hPowEqBy_28 : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply ZeroFreeHalfPlane.DivLeDivIffOfPosRightPrimesTheory.xLePow_7 (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, MeasurableCondition (2 * m) ((fun (_ : Nat.Primes) i μ => (iccLog m k wd r μ i).toNNReal) P) :=
    fun _ _ => ZeroFreeHalfPlane.DivLeDivIffOfPosRightPrimesTheory.measurableConditionGtIccLog_2 realInProof_44 hk hWdPos hr0
  have realInProof_87 : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (iccLog m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ logInProof_9 (mGe m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (iccLogNonneg m k wd r μ i)]
    exact ZeroFreeHalfPlane.DivLeDivIffOfPosRightPrimesTheory.iccLogBound realInProof_44 hk hWdPos hr0 μ i
  have hPowEqBy_58 : (h : ℝ) * S ^ 46 ≤ S ^ 47 := by
    rw [pow_succ S 46, mul_comm (S ^ 46)]
    have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
    exact mul_le_mul_of_nonneg_right (by linarith [hmp 2 (by norm_num)]) (by positivity)
  have hPowEqPowLePowRight_40 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqBy_68 : 4 * S ^ 47 ≤ S ^ 50 := by
    rw [show S ^ 50 = S ^ 3 * S ^ 47 by ring]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hSBound_3 3)) (by positivity)
  have hB : H₀ + h * S ^ 46 ≤ G := by linarith
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have h1 : 3 * (h : ℝ) / S ≤ 42 * (m : ℝ) ^ 2 / S := by
      apply div_le_div_of_nonneg_right _ hS0.le
      have := mul_le_mul_of_nonneg_left hm1 hm0.le
      linarith
    have h2 : 9200 * (m : ℝ) ^ 2 / S + 42 * (m : ℝ) ^ 2 / S = 9242 * (m : ℝ) ^ 2 / S := by ring
    linarith
  have hPowIdentity_16 : (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2)]
  have hPowEqBy_31 : 18485 * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 9 := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show (18485 : ℝ) ≤ m by linarith) (pow_pos hm0 8).le
    linarith
  have he : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 1 := by
    have h1 : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans hPowIdentity_16
    have h2 : 18484 * (m : ℝ) ^ 8 / S ≤ 1 := by
      rw [div_le_one hS0]; linarith [hmp 9 (by norm_num)]
    linarith
  have hL := ZeroFreeHalfPlane.Field.QuantitativeImpl.powGtMin w hreg hPowEqBy_28 hOneStrictBound_2 hSBound_6 hq₁ toNNRealInProof_28 unitInProof_3 ha realInProof_87 hB he unitInProof_2
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (matrixEqCard (2 ^ h) a (iccLog m k wd r μ i / logInProof_9 (mGe m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (iccLog m k wd r μ i).toNNReal) P i μ : ℝ) / logInProof_9 (mGe m) - α))) := by
    funext P α i μ
    rw [ZeroFreeHalfPlane.DivLeDivIffOfPosRightPrimesTheory.toNNRealEqMin_2]
    simp only [Real.coe_toNNReal _ (iccLogNonneg m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.DivLeDivIffOfPosRightPrimesTheory.monoInProof_4 hL ?_ ?_
  · have hsum : H₀ + h * S ^ 46 ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left hOneBound_39 hWdPos.le
      linarith
    have hClosedBallMembership : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left hOneBound_39 hWdPos.le
      linarith
    calc (2 : ℝ) ^ h / logInProof_9 (mGe m) * (H₀ + h * S ^ 46)
        ≤ (2 : ℝ) ^ h / logInProof_9 (mGe m) * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hOneStrictBound_2) hClosedBallMembership
      _ = (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  · have h1 : (2 : ℝ) ^ h / logInProof_9 (mGe m) * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
      have hE0 : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2 / S := by positivity
      calc (2 : ℝ) ^ h / logInProof_9 (mGe m) * (e₀ + 3 * h / S)
          ≤ (2 : ℝ) ^ h / logInProof_9 (mGe m) * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) hOneStrictBound_2) hE0
        _ ≤ 18484 * (m : ℝ) ^ 8 / S := hPowIdentity_16
    have h2 : 18484 * (m : ℝ) ^ 8 / S + 1 / S ≤ (m : ℝ) ^ 9 / S := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hS0.le
      have : (1 : ℝ) ≤ (m : ℝ) ^ 8 := one_le_pow₀ hm1
      linarith
    have h3 : (m : ℝ) ^ 9 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hS0 (by positivity)]
      have := hmp 39 (by norm_num)
      calc (m : ℝ) ^ 9 * (m : ℝ) ^ 30 = (m : ℝ) ^ 39 := by ring
        _ ≤ 1 * S := by linarith
    linarith

end DivLeDivIffOfPosRightPrimesTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
