module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.RpowPosOfPosNEqTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

theorem subalgebraBound_17 (β₀ A a : ℝ) (K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c : ℕ) (B C : ℝ) : ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (subalgebraInProof.sc.n : ℝ) ^ 2 * (((subalgebraInProof.K + 2 : ℕ) : ℝ) + 1) *
          Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log subalgebraInProof.x) / 10) ≤
        1 / (3 * Real.sqrt subalgebraInProof.x) := by
  have key : ∀ (F E x P e n K l : ℝ), 0 ≤ F → 0 ≤ E → 1 ≤ x → 48 * F * (1 + E) ≤ x → 1 ≤ P → 0 ≤ e →
      P * e * x ^ 9 ≤ 1 → 0 ≤ n → n ≤ 2 * x → 0 ≤ K → K ≤ 4 * x * P → 0 ≤ l → l ≤ (1 + E) * x →
      F * n ^ 2 * K * l * e ≤ 1 / (3 * Real.sqrt x) := by
    intro F E x P e n K l hF hE hx hxF hP he0 he hn0Impl hn hK0 hK hAlgebraMapNeZero hl
    have hx0 : 0 ≤ x := by linarith
    have hPe : 0 ≤ P * e := mul_nonneg (by linarith) he0
    have hn2 : n ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ hn0Impl hn 2
    have h1 : F * n ^ 2 * K * l * e ≤ F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e := by
      apply mul_le_mul_of_nonneg_right _ he0
      apply mul_le_mul _ hl hAlgebraMapNeZero (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hn2 hF) hK hK0 (by positivity)
    have hsq : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx0
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hSqrtPosIdentity : 0 < 3 * Real.sqrt x := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      linarith
    refine le_trans h1 ?_
    rw [le_div_iff₀ hSqrtPosIdentity]
    calc F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e * (3 * Real.sqrt x)
        = (48 * F * (1 + E)) * Real.sqrt x * x ^ 4 * (P * e) := by ring
      _ ≤ x * x * x ^ 4 * (P * e) := by
        apply mul_le_mul_of_nonneg_right _ hPe
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hxF hsq hs0 hx0
      _ = x ^ 6 * (P * e) := by ring
      _ ≤ x ^ 9 * (P * e) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by norm_num)) hPe
      _ = P * e * x ^ 9 := by ring
      _ ≤ 1 := he
  refine ⟨max 2 (48 * (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2) *
    (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)))), ?_⟩
  intro subalgebraInProof R hx
  have hx2 : 2 ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hAevalEqRange := le_trans (le_max_right _ _) hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  have hCLeH : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  have ht0Impl : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1
  have htx : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hE : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) :=
    add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
  have hPosOfMulPosRightIdentity : 0 < subalgebraInProof.x ^ a := Real.rpow_pos_of_pos hx0 a
  have hP1 : 1 ≤ subalgebraInProof.x ^ a := Real.one_le_rpow hx1 ha
  have hη := subalgebraInProof.hPowBound_8
  rw [Real.rpow_neg hx0.le] at hη
  have expInProof_150 : (subalgebraInProof.K : ℝ) * (subalgebraInProof.x ^ a)⁻¹ ≤ Real.log subalgebraInProof.x := by
    rw [← subalgebraInProof.valuationIdentityIdentity_5]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
  have hAevalGt_2 : (subalgebraInProof.K : ℝ) ≤ Real.log subalgebraInProof.x * subalgebraInProof.x ^ a := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hPosOfMulPosRightIdentity] at expInProof_150
  have hK : (((subalgebraInProof.K + 2 : ℕ) : ℝ) + 1) ≤ 4 * subalgebraInProof.x * subalgebraInProof.x ^ a := by
    push_cast
    have h1 : Real.log subalgebraInProof.x * subalgebraInProof.x ^ a ≤ subalgebraInProof.x * subalgebraInProof.x ^ a := mul_le_mul_of_nonneg_right htx hPosOfMulPosRightIdentity.le
    have h2 : subalgebraInProof.x ^ a ≤ subalgebraInProof.x * subalgebraInProof.x ^ a := le_mul_of_one_le_left hPosOfMulPosRightIdentity.le hx1
    linarith
  have hn : (subalgebraInProof.sc.n : ℝ) ≤ 2 * subalgebraInProof.x := by
    rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have hNormEqNormPosIff : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
  have hAlgebraMapNeZero : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by exact_mod_cast R.primeInProof_2.one_lt.le)
  have hlowImpl : ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log subalgebraInProof.x ≤ Real.log R.q₀ := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) R.hSubalgebraBound_2
  have hupImpl : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log subalgebraInProof.x := by
    rw [← Real.log_rpow hx0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne']
    exact Real.log_le_log hNormEqNormPosIff R.hSubalgebraBound
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : Real.log R.q₀ ≤ (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8))) * subalgebraInProof.x := by
    nlinarith [mul_le_mul_of_nonneg_left htx hE]
  have he : subalgebraInProof.x ^ a * Real.exp (-(Real.log R.q₀ - Real.log subalgebraInProof.x) / 10) * subalgebraInProof.x ^ 9 ≤ 1 := by
    have h9Impl : subalgebraInProof.x ^ 9 = Real.exp (9 * Real.log subalgebraInProof.x) := by
      rw [show (9 : ℝ) * Real.log subalgebraInProof.x = ((9 : ℕ) : ℝ) * Real.log subalgebraInProof.x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx0]
    rw [h9Impl, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (by linarith : (0 : ℝ) ≤ (cH : ℝ) - 1)) ht0Impl,
      mul_nonneg ha ht0Impl]
  exact key _ _ _ _ _ _ _ _ (by positivity) hE hx1 hAevalEqRange hP1 (Real.exp_pos _).le he (Nat.cast_nonneg _) hn
    (by positivity) hK hAlgebraMapNeZero hl

end ArtinLSeries.RpowPosOfPosNEqTheory
