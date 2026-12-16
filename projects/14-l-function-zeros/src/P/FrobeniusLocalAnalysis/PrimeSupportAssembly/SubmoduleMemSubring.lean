module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FactorialBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.Y'EqIPosTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleMemSubring : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      subalgebraInProof.sc.n ≤ R.r' ∧ (R.r' : ℝ) ≤ R.Z ∧ (subalgebraInProof.sc.n : ℝ) ≤ R.Z ∧ IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.sc.n subalgebraInProof.q ∧
      0 ≤ subalgebraInProof.spanInsert_2 ∧ subalgebraInProof.spanInsert_2 ≤ R.β * R.Z ∧ (R.r' : ℝ) * subalgebraInProof.a₀ ≤ subalgebraInProof.spanInsert_2 ∧
      2 * (R.β * (R.Z ^ 2)⁻¹) ≤ subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / (4 * (Fintype.card R.cardCharZero : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨algebraMapIdentity_13, hF⟩ := hF gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B
  obtain ⟨aevalSubalgebraCoe, hFactorialBound_4, hB⟩ := LogLeRpowDivSqrtEqRpowTheory.factorialBound ((a + 12) * cH + 10 * (a + 8)) B K₀
  refine ⟨max algebraMapIdentity_13 aevalSubalgebraCoe, fun subalgebraInProof R hx => ?_⟩
  have hxF : algebraMapIdentity_13 ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hxB : aevalSubalgebraCoe ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, hAdm, -, -, -, -, -, hP, -⟩ := hF subalgebraInProof R hxF
  obtain ⟨hSubalgebra_9, hContainsSpecialLinearEqHP⟩ := hB subalgebraInProof.x hxB
  have hx3 : (3 : ℝ) ≤ subalgebraInProof.x := le_trans hFactorialBound_4 hxB
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hLogIdentity_8 : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1
  have hS := subalgebraInProof.isDedekindDomainNeIsIntegral
  have coefficientNormInProof : (1 : ℝ) ≤ subalgebraInProof.sc.T := by linarith [subalgebraInProof.sc.tEqLeSelfPowLe]
  have hh1Impl : (1 : ℝ) ≤ subalgebraInProof.h := le_trans (one_le_pow₀ coefficientNormInProof) hS.hPowLeH
  have hOneLeLo : (1 : ℝ) ≤ subalgebraInProof.sc.lo :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof)) hS.mulBoundInProof_2
  have hLtOfMulLtMulLeft : subalgebraInProof.sc.lo ≤ subalgebraInProof.sc.Y := subalgebraInProof.sc.logLe_2
  have hLogBound_41 : Real.log subalgebraInProof.sc.Y ≤ B * Real.log subalgebraInProof.x := hS.hLogBound_5
  have hn : subalgebraInProof.sc.n = ⌈subalgebraInProof.x⌉₊ := hS.n_eq
  have hnx : (subalgebraInProof.sc.n : ℝ) ≤ subalgebraInProof.x + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hPowEqOneLePow_5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hQBound_2
  have hCoeffMembership : (Q : ℝ) ≤ K₀ := by exact_mod_cast R.hQBound
  have hLogEqBy_289 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLogEqLogLeLog_35 : Real.log Q ≤ Real.log K₀ := Real.log_le_log (by linarith) hCoeffMembership
  have hK0 : 0 ≤ Real.log K₀ := by linarith
  have hTwoLeIdentity : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.two_le
  have hLogEqBy_282 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log subalgebraInProof.x := by
    have h1 := Real.log_le_log (by linarith) R.hSubalgebraBound
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
  have hLogEqLogNonneg_114 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by linarith)
  have hSubalgebraIdentity_66 := subalgebraInProof.hPowLeLog
  have hSizeIdentity_3 := subalgebraInProof.logBound_14
  have hCastPosIdentity : (0 : ℝ) < subalgebraInProof.q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero subalgebraInProof.neZeroInProof.out)
  have hLogEqBy_271 : Real.log subalgebraInProof.q < (R.r' + 1) * Real.log Q + subalgebraInProof.sc.n * Real.log R.q₀ + 3 * Real.log subalgebraInProof.sc.lo := by
    have h := Real.log_lt_log hCastPosIdentity R.hSubalgebraStrictBound
    have hQne : ((Q : ℝ) ^ (R.r' + 1)) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < Q).ne'
    have hSubalgebraNePowNeZero : ((R.q₀ : ℝ) ^ subalgebraInProof.sc.n) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < R.q₀).ne'
    have hSubalgebraNePowNeZero_2 : (subalgebraInProof.sc.lo ^ 3) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Real.log_mul (mul_ne_zero hQne hSubalgebraNePowNeZero) hSubalgebraNePowNeZero_2, Real.log_mul hQne hSubalgebraNePowNeZero, Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  have hLogEqBy_59 : Real.log subalgebraInProof.sc.lo ≤ B * Real.log subalgebraInProof.x :=
    le_trans (Real.log_le_log (by linarith) hLtOfMulLtMulLeft) hLogBound_41
  have e1 : (subalgebraInProof.sc.n : ℝ) * Real.log Q ≤ (subalgebraInProof.x + 1) * Real.log K₀ :=
    mul_le_mul hnx hLogEqLogLeLog_35 (by linarith) (by linarith)
  have e2 : (subalgebraInProof.sc.n : ℝ) * Real.log R.q₀ ≤ (subalgebraInProof.x + 1) * (Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log subalgebraInProof.x) :=
    mul_le_mul hnx hLogEqBy_282 hLogEqLogNonneg_114 (by linarith)
  have e3Impl : Real.log K₀ ≤ (subalgebraInProof.x + 1) * Real.log K₀ := le_mul_of_one_le_left hK0 (by linarith)
  have hSubalgebraEqBy_39 : (subalgebraInProof.sc.n : ℝ) * Real.log Q ≤ R.r' * Real.log Q := by
    linarith [e1, e2, e3Impl, hLogEqBy_59, hSubalgebra_9, hSubalgebraIdentity_66, hLogEqBy_271, hLogEqLogLeLog_35]
  have hnr : subalgebraInProof.sc.n ≤ R.r' := by
    have : (subalgebraInProof.sc.n : ℝ) ≤ R.r' := le_of_mul_le_mul_right hSubalgebraEqBy_39 (by linarith)
    exact_mod_cast this
  have hQPos : (0 : ℝ) < Q := by linarith
  have hSubalgebraIdentity_31 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hOneLeLo)
  have negYInProof : (Q : ℝ) ^ R.r' ≤ subalgebraInProof.q :=
    calc (Q : ℝ) ^ R.r' = (Q : ℝ) ^ R.r' * 1 := (mul_one _).symm
      _ ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3) :=
          mul_le_mul_of_nonneg_left hSubalgebraIdentity_31 (pow_pos hQPos _).le
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 := by ring
      _ ≤ subalgebraInProof.q := R.hSubalgebraBound_3
  have hLogEqBy_262 : (R.r' : ℝ) * Real.log Q ≤ Real.log subalgebraInProof.q := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hQPos _) negYInProof
  have hSubalgebraEqBy_4 : (R.r' : ℝ) ≤ 2 * subalgebraInProof.x ^ 2 := by
    have : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) hLogEqBy_289
    linarith
  have hd1Impl : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have ha0 := R.hANonneg
  have hSubalgebraIdentity_18 : subalgebraInProof.x ^ (120 : ℕ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hCardIdentity_90 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hZ1 : (R.q₀ : ℝ) ^ 3 * subalgebraInProof.x ^ 120 ≤ R.Z :=
    le_trans (mul_le_mul hCardIdentity_90 hSubalgebraIdentity_18 (by positivity) (by positivity)) R.hCardLeZ
  have hPowEqOneLePow_86 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hTensorProductEqAlgebraMap : subalgebraInProof.x ^ 120 ≤ R.Z := le_trans (le_mul_of_one_le_left (by positivity) hPowEqOneLePow_86) hZ1
  have hPowEqLeTrans_58 : (8 : ℝ) ≤ subalgebraInProof.x ^ 112 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ subalgebraInProof.x) 112)
  have hSubalgebraEqPowNonneg : 8 * subalgebraInProof.x ^ 8 ≤ subalgebraInProof.x ^ 120 := by
    have h1 : subalgebraInProof.x ^ 120 = subalgebraInProof.x ^ 8 * subalgebraInProof.x ^ 112 := by ring
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left hPowEqLeTrans_58 (by positivity)
  have hSubalgebraEqPowLePowRight_3 : subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
  have hMulMemLattice : 2 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 120 := by linarith [hSubalgebraEqPowNonneg, hSubalgebraEqPowLePowRight_3, sq_nonneg subalgebraInProof.x]
  have hValuationEqBy_5 : 3 * subalgebraInProof.x ≤ subalgebraInProof.x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx3 hx0.le
  have hDepth_2 : subalgebraInProof.x + 1 ≤ 2 * subalgebraInProof.x ^ 2 := by linarith
  have ha₀ : subalgebraInProof.a₀ = subalgebraInProof.h * subalgebraInProof.x := rfl
  have hQMembership : subalgebraInProof.spanInsert_2 = 2 * subalgebraInProof.x ^ 2 * subalgebraInProof.a₀ := rfl
  have hSubalgebraEqMulNonneg_2 : 0 ≤ subalgebraInProof.a₀ := by rw [ha₀]; positivity
  have hPosOfNeZeroIdentity_3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have hSubalgebraEqBy_11 : subalgebraInProof.sc.n ≤ subalgebraInProof.mvPolynomialInProof_5 := by
    rw [hn]
    exact Nat.ceil_mono (by linarith)
  have hHahnSeriesIdentity : (1 : ℝ) ≤ R.sc'.Y := by linarith [R.Y'_eq, subalgebraInProof.sc.logLe]
  obtain ⟨hA1, hA2⟩ := hAdm
  have hLoEqNNReal : (0 : ℝ) ≤ R.sc'.lo := by linarith [R.hScEqSubalgebra]
  have hZ2 : (R.q₀ : ℝ) ^ 3 * (2 * subalgebraInProof.x ^ 2) ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left hMulMemLattice hPosOfNeZeroIdentity_3.le) hZ1
  have hP1 : (1 : ℝ) ≤ Fintype.card R.cardCharZero := by
    have : 0 < Fintype.card R.cardCharZero := by
      have : 0 < R.evalIdentity_12 := by unfold SubalgebraGamPrimitiveElementData.evalIdentity_12 logInProof_54; omega
      have : 0 < subalgebraInProof.I := R.I_pos
      simp only [SubalgebraGamPrimitiveElementData.cardCharZero, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  refine ⟨hnr, le_trans hSubalgebraEqBy_4 (le_trans hMulMemLattice hTensorProductEqAlgebraMap), le_trans hnx (le_trans hDepth_2 (le_trans hMulMemLattice hTensorProductEqAlgebraMap)),
    And.intro (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hHahnSeriesIdentity hSubalgebraEqBy_11) hLoEqNNReal) hA1) hA2,
    by rw [hQMembership]; positivity, ?_, ?_, ?_⟩
  · rw [hQMembership, R.β_eq, ← ha₀, div_mul_eq_mul_div, le_div_iff₀ hPosOfNeZeroIdentity_3]
    have := mul_le_mul_of_nonneg_left hZ2 hSubalgebraEqMulNonneg_2
    linarith
  · rw [hQMembership]
    exact mul_le_mul_of_nonneg_right hSubalgebraEqBy_4 hSubalgebraEqMulNonneg_2
  · have hSubalgebraIdentity_27 : subalgebraInProof.x ^ (-8 : ℝ) = (subalgebraInProof.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hZ0 : (0 : ℝ) < R.Z := by linarith [R.hZBound]
    have key : 8 * (Fintype.card R.cardCharZero : ℝ) * subalgebraInProof.x ^ 8 ≤ subalgebraInProof.I * (R.q₀ : ℝ) ^ 3 * R.Z ^ 2 := by
      have h1 : (Fintype.card R.cardCharZero : ℝ) * (8 * subalgebraInProof.x ^ 8) ≤ R.Z * R.Z :=
        mul_le_mul hP (le_trans hSubalgebraEqPowNonneg hTensorProductEqAlgebraMap) (by positivity) hZ0.le
      have h2 : (1 : ℝ) ≤ subalgebraInProof.I * (R.q₀ : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hI1 hPowEqOneLePow_86
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R.Z)
      linarith
    rw [hSubalgebraIdentity_27, R.β_eq, ← ha₀, le_div_iff₀ (by positivity)]
    have hSubalgebraIdentity_74 : (0 : ℝ) < subalgebraInProof.x ^ 8 := by positivity
    have lhs : 2 * (subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 * (R.Z ^ 2)⁻¹) * (4 * (Fintype.card R.cardCharZero : ℝ)) =
        subalgebraInProof.a₀ * (8 * Fintype.card R.cardCharZero) / ((R.q₀ : ℝ) ^ 3 * R.Z ^ 2) := by
      ring
    have rhs : subalgebraInProof.I * subalgebraInProof.a₀ * (subalgebraInProof.x ^ 8)⁻¹ = subalgebraInProof.a₀ * subalgebraInProof.I / subalgebraInProof.x ^ 8 := by
      ring
    rw [lhs, rhs, div_le_div_iff₀ (by positivity) hSubalgebraIdentity_74]
    have := mul_le_mul_of_nonneg_left key hSubalgebraEqMulNonneg_2
    linarith

end ArtinLSeries.Y'EqIPosTheory
