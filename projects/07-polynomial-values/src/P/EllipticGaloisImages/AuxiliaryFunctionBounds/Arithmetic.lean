import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem
import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldWeierstrassCurveCondition
import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition
import P.EllipticGaloisImages.SerreUniformityAndFreyMazur.NumberFieldStatement

namespace Arithmetic.SubTranscendentalCondition.ToBlocksCondition

open AbcStatement Corollaries NumberField Module Real

def arithmeticInProof_184 (d D : ℕ) : ℕ := (2 ^ 2 ^ (17500 * 2 ^ d) * D) ^ (1920 * d)

theorem logLePow_46 {d : ℕ} {A D : ℝ} (hD : 1 ≤ D) (hA : 10 ^ 54 * d ^ 6 * 2 ^ d ≤ A) (hA1 : 1 ≤ A) :
    corollariesInProof_12 d D (7 / 6) (A * (1 + log D)) ≤ (A * D) ^ (1920 * d) := by
  have differentiableOnEqExp : log D ≤ D - 1 := log_le_sub_one_of_pos (by linarith)
  have hLogNonneg : 0 ≤ log D := log_nonneg hD
  have h1 : (1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6) ≤ 72 * (A * D) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp (by linarith : 0 ≤ A), mul_le_mul hA1 hD zero_le_one (by linarith)]
  have h0 : 0 ≤ (1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6) := div_nonneg (by positivity) (by norm_num)
  have hX : (0 : ℝ) ≤ d ^ 6 * 2 ^ d := by positivity
  have h2 : 10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6)) ^ 2 ≤
      (A * D) ^ 3 :=
    calc _ ≤ 10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * (72 * (A * D)) ^ 2 := by gcongr
      _ = 72 ^ 2 * 10 ^ 50 * ((d : ℝ) ^ 6 * 2 ^ d) * (D * (A * D) ^ 2) := by ring
      _ ≤ A * (D * (A * D) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = (A * D) ^ 3 := by ring
  have h3 : (A * D) ^ (1920 * d) = ((A * D) ^ 3) ^ (640 * d) := by
    rw [← pow_mul, show 3 * (640 * d) = 1920 * d by omega]
  exact (pow_le_pow_left₀ (by positivity) h2 _).trans h3.ge

theorem sizeLeTower {d E : ℕ} (hE : 180 + 7 * d ≤ E) : 10 ^ 54 * d ^ 6 * 2 ^ d ≤ 2 ^ 2 ^ E :=
  calc 10 ^ 54 * d ^ 6 * 2 ^ d ≤ 2 ^ 180 * (2 ^ d) ^ 6 * 2 ^ d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6))
    _ = 2 ^ (180 + 7 * d) := by ring
    _ ≤ 2 ^ 2 ^ E := Nat.pow_le_pow_right two_pos (hE.trans Nat.lt_two_pow_self.le)

theorem relativeInequalityAt_8 (d : ℕ) : RelativeInequalityAt d (1 / 6) (2 ^ 2 ^ (17500 * 2 ^ d) : ℕ) := by
  have h : RelativeInequalityAt d (1 / (((5 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ d * (5 + 2)) : ℕ) :=
    Arithmetic.explicitRelativeAbc d 5
  rwa [show 2500 * 2 ^ d * (5 + 2) = 17500 * 2 ^ d by ring,
    show (((5 : ℕ) : ℝ) + 1) = 6 by norm_num] at h

variable (F : Type) [Field F] [NumberField F]

theorem finrankNonneg_3 : ∃ c : ℝ, 0 ≤ c ∧ LogarithmicRadicalCondition F (7 / 6) c ∧
    corollariesInProof_12 (finrank ℚ F) |(discr F : ℝ)| (7 / 6) c ≤ arithmeticInProof_184 (finrank ℚ F) (discr F).natAbs := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hd : finrank ℚ F < 2 ^ finrank ℚ F := Nat.lt_two_pow_self
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ 2 ^ (17500 * 2 ^ finrank ℚ F) := ⟨_, rfl⟩
  refine ⟨A * (1 + log |(discr F : ℝ)|), ?_, fun x h0 h1 => ?_, ?_⟩
  · have := log_nonneg hD
    positivity
  · have h := relativeInequalityAt_8 (finrank ℚ F) F rfl x h0 h1
    rwa [← hA, show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
  · refine (logLePow_46 hD ?_ ?_).trans_eq ?_
    · rw [hA]
      exact_mod_cast sizeLeTower (by omega)
    · rw [hA]
      exact_mod_cast Nat.one_le_two_pow
    · rw [arithmeticInProof_184, ← hA, Nat.cast_pow, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]

theorem finrankNonnegTransLt (h : NumberFieldWeierstrassCurveCondition_24) : FreyMazurOverNumberFields := fun F _ _ W₁ W₂ p h₁ h₂ hp hB hC =>
  have ⟨c, hc, habc, hle⟩ := finrankNonneg_3 F
  h F _ c (by norm_num) (by norm_num) hc habc W₁ W₂ p h₁ h₂ hp (hle.trans_lt (Nat.cast_lt.2 hB)) hC

theorem leTransLeMulOfPosRightLe {d D : ℕ} (hd : 1 ≤ d) (hD : 1 ≤ D) : 20 ≤ arithmeticInProof_184 d D := by
  have h1 : 5 ≤ 17500 * 2 ^ d := le_trans (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d))
  have h2 : 2 ^ 5 ≤ 2 ^ 2 ^ (17500 * 2 ^ d) :=
    Nat.pow_le_pow_right two_pos (h1.trans Nat.lt_two_pow_self.le)
  exact ((le_trans (by norm_num) h2).trans (Nat.le_mul_of_pos_right _ hD)).trans
    (Nat.le_self_pow (by omega) _)

theorem finrankNonnegArbitrary (h : NumberFieldWeierstrassCurveCondition_11) (hF : NumberFieldWeierstrassCurveCondition_13) :
    NumberFieldWeierstrassCurveCondition_4 arithmeticInProof_184 := fun F _ _ W p hΔ hValueNonneg_31 hp hB hD =>
  have ⟨c, hc, habc, hle⟩ := finrankNonneg_3 F
  have σ : F →+* ℂ := Classical.arbitrary _
  hF F W p hΔ hp ((leTransLeMulOfPosRightLe finrank_pos
      (Int.natAbs_pos.2 (discr_ne_zero F))).trans hB.le) hD
    (h F _ c (by norm_num) (by norm_num) hc habc W σ p hΔ (hValueNonneg_31 σ) hp (hle.trans_lt (Nat.cast_lt.2 hB)))

end Arithmetic.SubTranscendentalCondition.ToBlocksCondition
