module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.RpowPosOfPosNEqTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addLePow_229 {x : ℝ} (hx : 2 ≤ x) : (x + 1) * x ≤ x ^ 6 := by
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have h6Impl : x ^ 6 = x ^ 4 * x ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]

theorem logIdentity_6 (β₀ A a : ℝ) (K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      3 * Real.log subalgebraInProof.sc.lo + Real.log Q + subalgebraInProof.sc.n * R.valuationBound_2 * (((subalgebraInProof.K + 2 : ℕ) : ℝ) + 4) ≤
        Real.log subalgebraInProof.x ^ 2 := by
  refine ⟨max 2 (Real.exp (3 * |B| + Real.log K₀ + 1)), ?_⟩
  intro subalgebraInProof R hx
  have hx2 : (2 : ℝ) ≤ subalgebraInProof.x := (le_max_left _ _).trans hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hl : 3 * |B| + Real.log K₀ + 1 ≤ Real.log subalgebraInProof.x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (le_max_right _ _).trans hx
  have hK₀ : 0 ≤ Real.log (K₀ : ℝ) := Real.log_natCast_nonneg K₀
  have hB : 0 ≤ |B| := abs_nonneg B
  have hl1Impl : 1 ≤ Real.log subalgebraInProof.x := by linarith
  have hs := subalgebraInProof.isDedekindDomainNeIsIntegral
  have hT : (100 : ℝ) ≤ subalgebraInProof.sc.T := subalgebraInProof.sc.tEqLeSelfPowLe
  have hh : 1 ≤ subalgebraInProof.h := by
    have : (1 : ℝ) ≤ subalgebraInProof.sc.T ^ c := one_le_pow₀ (by linarith)
    linarith [hs.hPowLeH]
  have hOneLeLo : 1 ≤ subalgebraInProof.sc.lo := by
    have : (1 : ℝ) ≤ (subalgebraInProof.h * subalgebraInProof.sc.T) ^ c := one_le_pow₀ (by nlinarith)
    linarith [hs.mulBoundInProof_2]
  have hlo : Real.log subalgebraInProof.sc.lo ≤ |B| * Real.log subalgebraInProof.x :=
    calc Real.log subalgebraInProof.sc.lo ≤ Real.log subalgebraInProof.sc.Y := Real.log_le_log (by linarith) subalgebraInProof.sc.logLe_2
      _ ≤ B * Real.log subalgebraInProof.x := hs.hLogBound_5
      _ ≤ |B| * Real.log subalgebraInProof.x := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hQ : Real.log (Q : ℝ) ≤ Real.log (K₀ : ℝ) := by
    have h5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hQBound_2
    exact Real.log_le_log (by linarith) (by exact_mod_cast R.hQBound)
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hValuationBoundEqUnfold : 0 ≤ R.valuationBound_2 := div_nonneg hη.le (Nat.cast_nonneg _)
  have sinInProof_4 : R.valuationBound_2 ≤ subalgebraInProof.η * (subalgebraInProof.x ^ 6)⁻¹ := by
    have h := R.hSubalgebraBound_4
    rw [Real.rpow_neg hx0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hn : (subalgebraInProof.sc.n : ℝ) ≤ subalgebraInProof.x + 1 := by
    rw [hs.n_eq]
    exact (Nat.ceil_lt_add_one hx0.le).le
  have expInProof_150 : (subalgebraInProof.K : ℝ) * subalgebraInProof.η = Real.log subalgebraInProof.x := subalgebraInProof.valuationIdentityIdentity_5
  have hLe_71 : subalgebraInProof.η ≤ 1 / 50 := subalgebraInProof.hLe_3
  have hLogHeightEqBy : 0 < subalgebraInProof.x ^ 6 := by positivity
  have differentiableOnEqExp : Real.log subalgebraInProof.x + 1 ≤ subalgebraInProof.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h3 : (subalgebraInProof.sc.n : ℝ) * R.valuationBound_2 * (((subalgebraInProof.K + 2 : ℕ) : ℝ) + 4) ≤ 1 := by
    push_cast
    have hScInProof_4 : 0 ≤ (subalgebraInProof.K : ℝ) + 2 + 4 := by positivity
    have hnfImpl : (subalgebraInProof.sc.n : ℝ) * R.valuationBound_2 ≤ (subalgebraInProof.x + 1) * (subalgebraInProof.η * (subalgebraInProof.x ^ 6)⁻¹) :=
      mul_le_mul hn sinInProof_4 hValuationBoundEqUnfold (by linarith)
    calc (subalgebraInProof.sc.n : ℝ) * R.valuationBound_2 * ((subalgebraInProof.K : ℝ) + 2 + 4)
        ≤ (subalgebraInProof.x + 1) * (subalgebraInProof.η * (subalgebraInProof.x ^ 6)⁻¹) * ((subalgebraInProof.K : ℝ) + 2 + 4) :=
          mul_le_mul_of_nonneg_right hnfImpl hScInProof_4
      _ = (subalgebraInProof.x + 1) * ((subalgebraInProof.K : ℝ) * subalgebraInProof.η + 6 * subalgebraInProof.η) * (subalgebraInProof.x ^ 6)⁻¹ := by ring
      _ ≤ (subalgebraInProof.x + 1) * subalgebraInProof.x * (subalgebraInProof.x ^ 6)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hLogHeightEqBy.le)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [expInProof_150]
          linarith
      _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact (div_le_one hLogHeightEqBy).2 (addLePow_229 hx2)
  have h4 : 3 * |B| * Real.log subalgebraInProof.x + Real.log K₀ + 1 ≤ Real.log subalgebraInProof.x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ Real.log subalgebraInProof.x),
      mul_nonneg (sub_nonneg.2 hl1Impl) (by linarith : (0 : ℝ) ≤ Real.log K₀ + 1)]
  nlinarith

end ArtinLSeries.RpowPosOfPosNEqTheory
