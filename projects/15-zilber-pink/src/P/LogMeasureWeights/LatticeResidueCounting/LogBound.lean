module
public import P.LogMeasureWeights.LatticeResidueCounting.AbsNormEqHP
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.LogMeasureWeights.LatticeResidueCounting.AddMulEmodSelfLeft

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.DivLeDivRightIndexNonemptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

theorem unfoldSqrtLeSqrtLe {τ τ' h h' : ℝ} (hτ : 0 ≤ τ) (hdiagInProof : τ ≤ τ') (hh : 0 ≤ h) (permInProof_12 : h ≤ h') :
    toFunToLex τ h ≤ toFunToLex τ' h' := by
  unfold toFunToLex
  apply Real.sqrt_le_sqrt
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hτ hdiagInProof (by norm_num)
  have h2 : τ * h ≤ τ' * h' := mul_le_mul hdiagInProof permInProof_12 hh (le_trans hτ hdiagInProof)
  linarith

theorem sizeEqMul_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {Y N' : ℕ} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') :
    Fintype.card ((m : w.cardInProof_6 Y N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) = Y * (w.cardInProof_5 Y N' * w.cardInProof_5 Y N') := by
  have hd : Fintype.card w.D ≠ 0 := by
    haveI := w.ω.index_nonempty
    exact Fintype.card_ne_zero
  have hM : 2 ≤ w.cardInProof_5 Y N' := by
    unfold PairMemDomUpperData.cardInProof_5
    have h1 : Y * N' ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow hd _
    have h2 : Y * N' / Y = N' := Nat.mul_div_cancel_left _ (by omega)
    calc 2 ≤ N' := hN
      _ = Y * N' / Y := h2.symm
      _ ≤ (Y * N') ^ Fintype.card w.D / Y := Nat.div_le_div_right h1
  unfold PairMemDomUpperData.cardInProof_6
  exact ZeroFreeHalfPlane.sizeEqMul hY hM

theorem powBoundInProof_327 {Y N' P n c₁ d r : ℕ} (hd : 1 ≤ d) (hY : 1 ≤ Y) (hYBound : Y < P)
    (hr : r * P ^ (n + 1) = (c₁ * P ^ (n + 1)) ^ d) (hc : c₁ * P ^ (n + 1) ≤ Y * N') :
    P ^ (n + 1) * (P ^ n * (r * r)) ≤ Y * ((Y * N') ^ d / Y * ((Y * N') ^ d / Y)) := by
  obtain ⟨A', hA'⟩ : Y ∣ (Y * N') ^ d := Dvd.dvd.pow (dvd_mul_right Y N') (by omega)
  have hdivImpl : (Y * N') ^ d / Y = A' := by rw [hA', Nat.mul_div_cancel_left _ (by omega)]
  rw [hdivImpl]
  have hP : 0 < P := by omega
  have key : (r * P ^ (n + 1)) ^ 2 ≤ ((Y * N') ^ d) ^ 2 := by
    rw [hr]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hc d) 2
  rw [hA'] at key
  apply Nat.le_of_mul_le_mul_left _ hP
  calc P * (P ^ (n + 1) * (P ^ n * (r * r))) = (r * P ^ (n + 1)) ^ 2 := by ring
    _ ≤ (Y * A') ^ 2 := key
    _ = Y * (Y * (A' * A')) := by ring
    _ ≤ P * (Y * (A' * A')) := Nat.mul_le_mul_right _ hYBound.le

theorem logBound_35 {Y M : ℕ} (hY : 1 ≤ Y) (hM : 1 ≤ M) :
    Real.log ((Y * (M * M) : ℕ) : ℝ) ≤ 2 * Real.log ((Y : ℝ) * M) := by
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e : (2 : ℝ) * Real.log ((Y : ℝ) * M) = Real.log (((Y : ℝ) * M) ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [e]
  push_cast
  apply Real.log_le_log (by positivity)
  have h : (Y : ℝ) * (M * M) * 1 ≤ (Y : ℝ) * (M * M) * Y :=
    mul_le_mul_of_nonneg_left hY' (by positivity)
  nlinarith [h]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.DivLeDivRightIndexNonemptyTheory
