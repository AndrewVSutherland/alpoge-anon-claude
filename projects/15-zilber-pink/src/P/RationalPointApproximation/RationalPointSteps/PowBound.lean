module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.ResidueConePoints.ProfileSpans.DistLeMatrix
public import P.RationalPointApproximation.RationalPointSteps.CastFin
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.GaussianModels.StepRankIntegrals.BotLtStep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mulBoundInProof_104 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have hClosedBallMembership : 0 < X := by linarith
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have hPowEqPowLtOne_2 : 0 ≤ X ^ 7 := by positivity
  have key : 1280000 * X ^ 7 ≤ Λ := by
    have h3Impl : (1280000 : ℝ) ≤ X ^ 3 := le_trans (by norm_num) h3
    calc 1280000 * X ^ 7 ≤ X ^ 3 * X ^ 7 := mul_le_mul_of_nonneg_right h3Impl hPowEqPowLtOne_2
      _ = X ^ 10 := by ring
      _ ≤ Λ := hΛ
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 6 * (64 * X) = 1280000 * X ^ 7 := by ring
  linarith only [h1, e2, key]

theorem numberFieldLeAdd (a : ℤ) (i i' : Fin 2) :
    NumberField.house (((matrixInProof_31 ((a : ℤ) : 𝓞 L)) i i' : 𝓞 L) : L) ≤ |(a : ℝ)| + 1 := by
  have h0 := NumberField.house_intCast (K := L) 0
  have h1 := NumberField.house_intCast (K := L) 1
  have ha := NumberField.house_intCast (K := L) (-a)
  simp only [Int.cast_zero, abs_zero, Int.cast_one, abs_one, Int.cast_neg, abs_neg] at h0 h1 ha
  have hab := abs_nonneg (a : ℝ)
  fin_cases i <;> fin_cases i' <;> simp [matrixInProof_31, h0, h1, ha] <;> linarith

theorem matrixEqSub (a a' : ℤ) :
    matrixInProof_31 ((a : ℤ) : 𝓞 L) 0 0 * matrixInProof_31 ((a' : ℤ) : 𝓞 L) 0 1 - matrixInProof_31 ((a : ℤ) : 𝓞 L) 0 1 * matrixInProof_31 ((a' : ℤ) : 𝓞 L) 0 0 =
      (((a - a' : ℤ)) : 𝓞 L) := by
  simp [matrixInProof_31]
  ring

theorem addBound_221 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

theorem dLeOne_2 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem logBound_164 {Hn k recInl : ℕ} {T R B subringMvPolynomial : ℝ} (realInProof_46 : (0 : ℝ) < Hn) (hValueEqZero_15 : (0 : ℝ) < k) (hSPos : 0 < subringMvPolynomial)
    (hLogLeT_3 : Real.log Hn ≤ T) (recInl_5 : (recInl : ℝ) ≤ R) (hlinImpl : (k : ℝ) + T + R + B + 1 ≤ subringMvPolynomial) (hB0 : 0 ≤ B)
    (realInProof_105 : (k : ℝ) * recInl ≤ subringMvPolynomial) (hk1Impl : (1 : ℝ) ≤ k) (hR0Impl : 0 ≤ R) :
    Real.log (2 * Hn * k * recInl) ≤ subringMvPolynomial ∧ Real.log (2 * Hn * ((k : ℝ) * recInl + 1)) ≤ 2 * subringMvPolynomial := by
  have l2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hL : Real.log (2 * Hn * k * recInl) ≤ subringMvPolynomial := by
    rcases Nat.eq_zero_or_pos recInl with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact hSPos.le
    · have hOneLeRecInl : (1 : ℝ) ≤ recInl := by exact_mod_cast hpos
      rw [Real.log_mul (mul_pos (mul_pos      two_pos realInProof_46) hValueEqZero_15).ne' (lt_of_lt_of_le one_pos hOneLeRecInl).ne',
        Real.log_mul (mul_pos two_pos         realInProof_46).ne' hValueEqZero_15.ne', Real.log_mul two_ne_zero realInProof_46.ne']
      have prodEqZero := Real.log_le_sub_one_of_pos hValueEqZero_15
      have mulMemToSubmodule := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeRecInl)
      linarith only [l2Impl, prodEqZero, mulMemToSubmodule, hLogLeT_3, recInl_5, hlinImpl, hB0]
  have hL2 : Real.log (2 * Hn * ((k : ℝ) * recInl + 1)) ≤ 2 * subringMvPolynomial := by
    have hp1 : (0 : ℝ) < (k : ℝ) * recInl + 1 := by positivity
    rw [Real.log_mul (mul_pos two_pos realInProof_46).ne' hp1.ne', Real.log_mul two_ne_zero realInProof_46.ne']
    have expLeNorm := Real.log_le_sub_one_of_pos hp1
    linarith only [l2Impl, expLeNorm, hLogLeT_3, realInProof_105, hlinImpl, hk1Impl, hR0Impl, hB0]
  exact ⟨hL, hL2⟩

theorem powBoundInProof_330 {D c B subringMvPolynomial K Λ k T R : ℝ} (hK : K = 1 / (8 * subringMvPolynomial)) (hLe_79 : 300 ≤ subringMvPolynomial) (hΛ : subringMvPolynomial ^ 10 ≤ Λ)
    (hCBound_6 : c ≤ subringMvPolynomial) (hlinImpl : k + T + R + B + 1 ≤ subringMvPolynomial) (hk1Impl : 1 ≤ k) (hR0Impl : 0 ≤ R) (hT0Impl : 0 ≤ T) (hS1 : 1 ≤ subringMvPolynomial)
    (frameInProof_2 : subringMvPolynomial ≤ subringMvPolynomial ^ 4) (hDNonneg : 0 ≤ D) (hDBound_3 : D ≤ subringMvPolynomial) (hSPos : 0 < subringMvPolynomial) :
    D * (B + 4 * subringMvPolynomial ^ 4 + c * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4))) / (K * Λ) ≤ 1 / 8 := by
  rw [hK]
  refine mulBoundInProof_104 hLe_79 hΛ ?_
  have e : c * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4)) = c * (8 * subringMvPolynomial ^ 2) := by ring
  have h8Impl : c * (8 * subringMvPolynomial ^ 2) ≤ subringMvPolynomial * (8 * subringMvPolynomial ^ 2) := mul_le_mul_of_nonneg_right hCBound_6 (by positivity)
  have hHouseIntCast : B ≤ subringMvPolynomial := by linarith only [hlinImpl, hk1Impl, hR0Impl, hT0Impl]
  have ltTransPolynomialIdentityLt : subringMvPolynomial ^ 3 ≤ subringMvPolynomial ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have e3Impl : subringMvPolynomial * (8 * subringMvPolynomial ^ 2) = 8 * subringMvPolynomial ^ 3 := by ring
  have hinImpl : B + 4 * subringMvPolynomial ^ 4 + c * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4)) ≤ 13 * subringMvPolynomial ^ 4 := by
    linarith only [e, h8Impl, e3Impl, ltTransPolynomialIdentityLt, hHouseIntCast, frameInProof_2]
  have h1 := mul_le_mul_of_nonneg_left hinImpl hDNonneg
  have h2 : D * (13 * subringMvPolynomial ^ 4) ≤ subringMvPolynomial * (13 * subringMvPolynomial ^ 4) := mul_le_mul_of_nonneg_right hDBound_3 (by positivity)
  have e5 : subringMvPolynomial * (13 * subringMvPolynomial ^ 4) = 13 * subringMvPolynomial ^ 5 := by ring
  have hPowEqLeTrans_6 : subringMvPolynomial ^ 5 ≤ subringMvPolynomial ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith only [h1, h2, e5, hPowEqLeTrans_6, pow_nonneg hSPos.le 6]

theorem powBoundInProof_254 {k r s c l S B : ℝ} (hCBound_6 : c ≤ S) (hsq : (k * r) ^ 2 ≤ S ^ 2) (hSPos : 0 < S)
    (hOneLeC_2 : 1 ≤ c) (hL : l ≤ S) (hSLeMul_2 : s ≤ k * B) (hBS : k * B ≤ S) (realInProof_105 : k * r ≤ S) (hs0 : 0 ≤ s)
    (hAlgebraMapNeZero : 0 ≤ c * (k * r) ^ 2 * l) :
    2 * k * r * (s + c * (k * r) ^ 2 * l) ≤ 2 * S * (S + S ^ 4) := by
  have ha : c * (k * r) ^ 2 * l ≤ S * S ^ 2 * S := by
    have hb : c * (k * r) ^ 2 ≤ S * S ^ 2 := mul_le_mul hCBound_6 hsq (sq_nonneg _) hSPos.le
    have hc0 : 0 ≤ c * (k * r) ^ 2 := mul_nonneg (by linarith only [hOneLeC_2]) (sq_nonneg _)
    calc c * (k * r) ^ 2 * l ≤ c * (k * r) ^ 2 * S := mul_le_mul_of_nonneg_left hL hc0
      _ ≤ S * S ^ 2 * S := mul_le_mul_of_nonneg_right hb hSPos.le
  have e : S * S ^ 2 * S = S ^ 4 := by ring
  have hinImpl : s + c * (k * r) ^ 2 * l ≤ S + S ^ 4 := by linarith only [ha, e, hSLeMul_2, hBS]
  have hAddLePmin : 2 * k * r ≤ 2 * S := by linarith only [realInProof_105]
  calc _ ≤ 2 * S * (s + c * (k * r) ^ 2 * l) :=
        mul_le_mul_of_nonneg_right hAddLePmin (by linarith only [hs0, hAlgebraMapNeZero])
    _ ≤ 2 * S * (S + S ^ 4) := mul_le_mul_of_nonneg_left hinImpl (by linarith only [hSPos])

end ZeroFreeHalfPlane.Field.QuantitativeImpl
