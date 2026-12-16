module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem withZeroIdentity_18 (w : PrImpl L) (q : ℕ) (y : L) :
    pMemIdeal w q y = -((WithZero.log (w.valuation L y) : ℤ) : ℝ) / (valuationIdentity w (q : L) : ℝ) := by
  simp [pMemIdeal, valuationIdentity]

private theorem valuationIdentityStrictBound_3 {w : PrImpl L} {q : ℕ} (hw : Over w q) : (0 : ℝ) < valuationIdentity w (q : L) := by
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hq0Impl
  have h := (WithZero.log_lt_log h0 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  have : (0 : ℤ) < valuationIdentity w (q : L) := by
    unfold valuationIdentity
    omega
  exact_mod_cast this

private theorem valueEqZero_431 (w : PrImpl L) (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    pMemIdeal w q y = 0 := by
  rw [withZeroIdentity_18, h, WithZero.log_one]
  simp

private theorem valuePos_225 {w : PrImpl L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0)
    (h : w.valuation L y < 1) : 0 < pMemIdeal w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  rw [withZeroIdentity_18]
  have : (0 : ℝ) < -((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by
    have : ((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by exact_mod_cast hl
    linarith
  exact div_pos this (valuationIdentityStrictBound_3 hw)

private theorem valueNeg_9 {w : PrImpl L} {q : ℕ} (hw : Over w q) {y : L}
    (h : 1 < w.valuation L y) : pMemIdeal w q y < 0 := by
  have h0 : w.valuation L y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hl := (WithZero.log_lt_log one_ne_zero h0).2 h
  rw [WithZero.log_one] at hl
  rw [withZeroIdentity_18]
  have : -((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by
    have : (0 : ℝ) < ((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by exact_mod_cast hl
    linarith
  exact div_neg_of_neg_of_pos this (valuationIdentityStrictBound_3 hw)

private theorem mapInvWithZeroEq (w : PrImpl L) (q : ℕ) (y : L) : pMemIdeal w q y⁻¹ = -pMemIdeal w q y := by
  rw [withZeroIdentity_18, withZeroIdentity_18, map_inv₀, WithZero.log_inv]
  push_cast
  ring

private theorem powEqMul_64 (w : PrImpl L) (q : ℕ) (y : L) : pMemIdeal w q (-(y ^ 2)⁻¹) = -2 * pMemIdeal w q y := by
  rw [withZeroIdentity_18, withZeroIdentity_18, Valuation.map_neg, map_inv₀, map_pow, WithZero.log_inv, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  push_cast
  ring

theorem subNeZeroMapOne : NumberFieldOverCondition_8 := by
  intro L _ _ w q y hy0 hy1 hw
  have submoduleSubfield_55 : (1 : L) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have hMapOneIdentity_2 : pMemIdeal w q 1 = 0 := valueEqZero_431 w q (map_one _)
  have hValuationIdentity_115 : pMemIdeal w q (-1) = 0 := valueEqZero_431 w q (by rw [Valuation.map_neg, map_one])
  rcases lt_trichotomy (w.valuation L y) 1 with h | h | h
  ·
    have hv1 : w.valuation L (1 - y) = 1 := Valuation.map_one_sub_of_lt _ h
    have hpos := valuePos_225 hw hy0 h
    have h1 := valueEqZero_431 w q hv1
    refine ⟨0, by simpa [arithmeticSubmoduleMatrix_2] using h.le, ?_, fun hu => absurd hu.1 h.ne⟩
    simp only [maxInProof_10, arithmeticSubmoduleMatrix_2, arithmeticSubmoduleMatrix_5, Matrix.cons_val_zero, h1, hMapOneIdentity_2]
    simp only [max_def]
    split_ifs <;> linarith
  ·
    have hle : w.valuation L (1 - y) ≤ 1 := Valuation.map_sub_le _ (map_one _).le h.le
    have h0 := valueEqZero_431 w q h
    rcases hle.lt_or_eq with h' | h'
    · have hpos := valuePos_225 hw submoduleSubfield_55 h'
      refine ⟨1, by simpa [arithmeticSubmoduleMatrix_2] using h'.le, ?_, fun hu => absurd hu.2 h'.ne⟩
      simp only [maxInProof_10, arithmeticSubmoduleMatrix_2, arithmeticSubmoduleMatrix_5, Matrix.cons_val_one, Matrix.cons_val_zero, h0, hValuationIdentity_115]
      simp only [max_def]
      split_ifs <;> linarith
    · have h1 := valueEqZero_431 w q h'
      refine ⟨0, by simpa [arithmeticSubmoduleMatrix_2] using h.le, ?_, fun _ => by simpa [arithmeticSubmoduleMatrix_2] using h0⟩
      simp only [maxInProof_10, arithmeticSubmoduleMatrix_2, arithmeticSubmoduleMatrix_5, Matrix.cons_val_zero, h0, h1, hMapOneIdentity_2]
      simp only [max_def]
      split_ifs <;> linarith
  ·
    have hv1 : w.valuation L (1 - y) = w.valuation L y := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    have hneg := valueNeg_9 hw h
    have hFderivEqBy := valueNeg_9 hw (hv1 ▸ h)
    refine ⟨2, ?_, ?_, fun hu => absurd hu.1 h.ne'⟩
    · change w.valuation L y⁻¹ ≤ 1
      rw [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ h).le
    · change maxInProof_10 (pMemIdeal w q) y = pMemIdeal w q y⁻¹ - pMemIdeal w q (-(y ^ 2)⁻¹)
      rw [mapInvWithZeroEq, powEqMul_64, maxInProof_10]
      have hvImpl := withZeroIdentity_18 w q (1 - y)
      rw [hv1, ← withZeroIdentity_18] at hvImpl
      rw [hvImpl]
      simp only [max_def]
      split_ifs <;> linarith

end Arithmetic.WittVectorMethod.NumberFieldSide
