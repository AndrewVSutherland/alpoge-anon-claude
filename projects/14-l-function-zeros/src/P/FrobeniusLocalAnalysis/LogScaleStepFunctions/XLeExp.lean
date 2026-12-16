module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExpLog

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisBigOperatorsTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem xLeExp_6 (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (η η' h Z : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h)
    (hη : 0 < η') (hη₁ : η' ≤ 1 / 50), x ^ (-a) ≤ η → η * x ^ (-7 : ℝ) ≤ η' → (K₁ : ℝ) * η' = Real.log x → x ≤ q₀ →
    (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ (expLog_5 x η' h q₀ K₁ hh hη hη₁).β ∧
      (expLog_5 x η' h q₀ K₁ hh hη hη₁).β ≤ h * x / (q₀ : ℝ) ^ 2 ∧
      ((expLog_5 x η' h q₀ K₁ hh hη hη₁).K : ℝ) ≤ Z ∧
      Real.exp ((expLog_5 x η' h q₀ K₁ hh hη hη₁).K * (expLog_5 x η' h q₀ K₁ hh hη hη₁).η) ≤ Z := by
  refine ⟨3, ?_⟩
  intro x hx η η' h Z q₀ K₁ hh hη hη₁ hAddIdentity_16 hValueEqZero_55 hK₁ hxq hZImpl
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hq3 : (3 : ℝ) ≤ q₀ := le_trans hx hxq
  have hq0Impl : (0 : ℝ) < q₀ := by linarith
  have hq2Impl : (0 : ℝ) < (q₀ : ℝ) ^ 2 := by positivity
  have hPowIdentity_635 : x ≤ (q₀ : ℝ) ^ 2 := by nlinarith
  set A := Real.log ((q₀ : ℝ) ^ 2 / x) with hAEqAdd
  have hA : 0 ≤ A := Real.log_nonneg ((one_le_div hx0).mpr hPowIdentity_635)
  have hExpEqBy_38 : Real.exp (-A) = x / (q₀ : ℝ) ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos hq2Impl hx0), inv_div]
  have hLogIdentity_390 : Real.log ((q₀ : ℝ) ^ 2) = A + Real.log x := by
    rw [hAEqAdd, Real.log_div hq2Impl.ne' hx0.ne']; ring
  set subringInProof_43 := logInProof_83 x η' q₀ with subringLog_2
  have hSubringEqLeCeil_2 : A / η' ≤ (subringInProof_43 : ℝ) := Nat.le_ceil _
  have hSubringEqCeilLtAddOne : (subringInProof_43 : ℝ) < A / η' + 1 := Nat.ceil_lt_add_one (div_nonneg hA hη.le)
  have hlo : A ≤ (subringInProof_43 : ℝ) * η' := (div_le_iff₀ hη).mp hSubringEqLeCeil_2
  have hhi : (subringInProof_43 : ℝ) * η' < A + η' := by
    have := mul_lt_mul_of_pos_right hSubringEqCeilLtAddOne hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have hOneBound_22 : η' ≤ 1 := by linarith
  have hβ : (expLog_5 x η' h q₀ K₁ hh hη hη₁).β = h * Real.exp (-((subringInProof_43 : ℝ) * η')) := rfl
  have hK : ((expLog_5 x η' h q₀ K₁ hh hη hη₁).K : ℝ) = (subringInProof_43 : ℝ) + K₁ := by
    show ((subringInProof_43 + K₁ : ℕ) : ℝ) = _
    push_cast; ring
  have fromBlocksApply_5 : (expLog_5 x η' h q₀ K₁ hh hη hη₁).η = η' := rfl
  have hS : ((expLog_5 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η' ≤ Real.log ((q₀ : ℝ) ^ 2) + 1 := by
    rw [hK, add_mul, hK₁, hLogIdentity_390]; linarith
  have logInProof_150 : Real.log ((q₀ : ℝ) ^ 2) + 1 ≤ (q₀ : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos hq2Impl; linarith
  have realInProof_63 : 1 ≤ x ^ (a + 7) * η' := by
    have hpowImpl : x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      have : a + 7 + (-a + -7) = 0 := by ring
      rw [this, Real.rpow_zero]
    have h1 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η * x ^ (-7 : ℝ) :=
      mul_le_mul_of_nonneg_right hAddIdentity_16 (Real.rpow_nonneg hx0.le _)
    have h2 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η' := le_trans h1 hValueEqZero_55
    calc (1 : ℝ) = x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) := hpowImpl.symm
      _ ≤ x ^ (a + 7) * η' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
  have hValuationEqPowLtOne : x ^ (a + 7) ≤ x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxpos : 0 ≤ x ^ (a + 7) := Real.rpow_nonneg hx0.le _
  have hPowLeX_3 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have hMapDivIdentity_2 : (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 10 := by
    have h8Impl : (3 : ℝ) ≤ (q₀ : ℝ) ^ 8 := by
      calc (3 : ℝ) ≤ q₀ := hq3
        _ = (q₀ : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q₀ : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h8Impl hq2Impl.le
      _ = (q₀ : ℝ) ^ 10 := by ring
  have hAevalIdentity_10 : (q₀ : ℝ) ^ 10 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity) hPowLeX_3) hZImpl
  have hExpIdentity_2 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    rw [hβ]
    have hle : -(A + 1) ≤ -((subringInProof_43 : ℝ) * η') := by linarith
    have : Real.exp (-(A + 1)) = x / (q₀ : ℝ) ^ 2 / Real.exp 1 := by
      rw [neg_add, Real.exp_add, hExpEqBy_38, Real.exp_neg, div_eq_mul_inv]
      ring
    calc h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) = h * Real.exp (-(A + 1)) := by
          rw [this]; field_simp
      _ ≤ h * Real.exp (-((subringInProof_43 : ℝ) * η')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
  ·
    rw [hβ]
    have hle : -((subringInProof_43 : ℝ) * η') ≤ -A := by linarith
    calc h * Real.exp (-((subringInProof_43 : ℝ) * η')) ≤ h * Real.exp (-A) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
      _ = h * x / (q₀ : ℝ) ^ 2 := by rw [hExpEqBy_38]; ring
  ·
    have hK0 : (0 : ℝ) ≤ ((expLog_5 x η' h q₀ K₁ hh hη hη₁).K : ℝ) := Nat.cast_nonneg _
    calc ((expLog_5 x η' h q₀ K₁ hh hη hη₁).K : ℝ)
        ≤ ((expLog_5 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * (x ^ (a + 7) * η') :=
          le_mul_of_one_le_right hK0 realInProof_63
      _ = (((expLog_5 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η') * x ^ (a + 7) := by ring
      _ ≤ (q₀ : ℝ) ^ 2 * x ^ (a + 7) :=
          mul_le_mul_of_nonneg_right (le_trans hS logInProof_150) hxpos
      _ ≤ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) := by
          apply mul_le_mul (by nlinarith) hValuationEqPowLtOne hxpos (by positivity)
      _ ≤ Z := hZImpl
  ·
    rw [fromBlocksApply_5]
    calc Real.exp (((expLog_5 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η')
        ≤ Real.exp (Real.log ((q₀ : ℝ) ^ 2) + 1) := Real.exp_le_exp.mpr hS
      _ = (q₀ : ℝ) ^ 2 * Real.exp 1 := by rw [Real.exp_add, Real.exp_log hq2Impl]
      _ ≤ (q₀ : ℝ) ^ 2 * 3 := mul_le_mul_of_nonneg_left hExpIdentity_2 hq2Impl.le
      _ ≤ (q₀ : ℝ) ^ 10 := hMapDivIdentity_2
      _ ≤ Z := hAevalIdentity_10

end ArtinLSeries.IsGaloisBigOperatorsTheory
