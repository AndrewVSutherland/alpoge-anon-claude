module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpGe
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapLeH

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.subalgebraBound_7 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p ≤ subalgebraInProof.a₀ * subalgebraInProof.x ^ 2 := by
  intro β₀ A a K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 + 2 * (|G| + 1) := ⟨_, rfl⟩
  have hk0Impl : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨x₁, hx₁⟩ := expGe (2 * k * (1 + k))
  refine ⟨x₁, fun subalgebraInProof R hx => ?_⟩
  obtain ⟨he, hK⟩ := hx₁ subalgebraInProof.x hx
  have hx0 : 0 < subalgebraInProof.x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hx1 : 1 ≤ subalgebraInProof.x := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  have hl1Impl : 1 ≤ Real.log subalgebraInProof.x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have listHeightLog : 0 ≤ subalgebraInProof.h := le_trans (pow_nonneg (by linarith [R.hZBound]) _) R.hGamLeSubalgebra
  have ha₀ : 0 ≤ subalgebraInProof.a₀ := mul_nonneg listHeightLog hx0.le
  have hsum : ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p =
      ((subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := by
    calc ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p =
        ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * (fun n : ℕ => (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ / n) (p.1.P : ℕ) := rfl
      _ = ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log P * (fun n : ℕ => (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ / n) P :=
            R.subalgebraEqIic_2 (fun n : ℕ => (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ / n)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun P _ => by beta_reduce; ring
  have hPowEqOneLePow_2 : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.primeInProof_2.pos
  have hS := iicLtLog (R.q₀ ^ 2) K₀ hPowEqOneLePow_2
  have hS0 : 0 ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P :=
    Finset.sum_nonneg fun P _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hGLeLamIdentity : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ k * Real.log subalgebraInProof.x := by
    have hNormEqNormPosIff : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
    have hlq : Real.log R.q₀ ≤ 1 + |G| * Real.log subalgebraInProof.x := by
      have hle : (R.q₀ : ℝ) ≤ 2 * subalgebraInProof.x ^ G := by rw [hG]; exact R.hSubalgebraBound
      calc Real.log R.q₀ ≤ Real.log (2 * subalgebraInProof.x ^ G) := Real.log_le_log hNormEqNormPosIff hle
        _ = Real.log 2 + G * Real.log subalgebraInProof.x := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
        _ ≤ 1 + |G| * Real.log subalgebraInProof.x := by
            have h2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
            have h3 : G * Real.log subalgebraInProof.x ≤ |G| * Real.log subalgebraInProof.x :=
              mul_le_mul_of_nonneg_right (le_abs_self G) (by linarith)
            linarith
    rw [Nat.cast_pow, Real.log_pow]
    have : 0 ≤ |G| * Real.log subalgebraInProof.x := mul_nonneg (abs_nonneg G) (by linarith)
    rw [hk]; push_cast; nlinarith
  have hLogEqLogNatCastNonneg_18 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hSLeMul : ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P ≤
      k * (1 + k) * Real.log subalgebraInProof.x ^ 2 := by
    have hLogEqMulNonneg_11 : 0 ≤ k * Real.log subalgebraInProof.x := mul_nonneg hk0Impl (by linarith)
    calc _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := hS
      _ ≤ (k * Real.log subalgebraInProof.x) * (1 + k * Real.log subalgebraInProof.x) :=
          mul_le_mul hGLeLamIdentity (by linarith) (by linarith) hLogEqMulNonneg_11
      _ ≤ k * (1 + k) * Real.log subalgebraInProof.x ^ 2 := by
          have t : k * Real.log subalgebraInProof.x ≤ k * Real.log subalgebraInProof.x ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) hk0Impl
          nlinarith
  have hmqImpl : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ 2 * subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := by
    have h0 : 0 ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := by positivity
    have h1 : 1 ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 :=
      one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ hl1Impl)
    have := Nat.ceil_lt_add_one h0
    unfold QuantitativeNeZeroStartScData.mvPolynomialInProof_5
    linarith
  calc ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * subalgebraInProof.bMembership p
      = ((subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := hsum
    _ ≤ (2 * subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 * subalgebraInProof.a₀) * (k * (1 + k) * Real.log subalgebraInProof.x ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hmqImpl ha₀) hSLeMul hS0
          (mul_nonneg (by positivity) ha₀)
    _ = subalgebraInProof.a₀ * subalgebraInProof.x * (2 * k * (1 + k) * Real.log subalgebraInProof.x ^ 4) := by ring
    _ ≤ subalgebraInProof.a₀ * subalgebraInProof.x * subalgebraInProof.x := mul_le_mul_of_nonneg_left hK (mul_nonneg ha₀ hx0.le)
    _ = subalgebraInProof.a₀ * subalgebraInProof.x ^ 2 := by ring

theorem SubalgebraGamPrimitiveElementData.subalgebraBound_6 :
    ∀ (C : ℝ) (β₀ A a : ℝ) (K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      C * subalgebraInProof.w.algebraMapInProof * R.Z ^ 20 * Real.log (R.Z ^ 20 * (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp +
          subalgebraInProof.a₀ * subalgebraInProof.x ^ 5 * Real.sqrt subalgebraInProof.I) / (subalgebraInProof.x * (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp))⁻¹) ^ 2 + 10 ≤ subalgebraInProof.h := by
  intro C β₀ A a K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B
  refine ⟨6000 * |C| + 2, fun subalgebraInProof R hx => ?_⟩
  have hx1 : 1 ≤ subalgebraInProof.x := by have := abs_nonneg C; linarith
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hSingleIdentityDivisibility : 1 ≤ 4 * (a + 30) := by linarith [R.hANonneg]
  have hq1Impl : 1 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le)
  have realInProof_42 : subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hq1Impl) R.hCardLeZ
  have hxZImpl : subalgebraInProof.x ≤ R.Z := by
    calc subalgebraInProof.x = subalgebraInProof.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 hSingleIdentityDivisibility
      _ ≤ R.Z := realInProof_42
  have hAddLeZ_2 : 6000 * |C| + 2 ≤ R.Z := le_trans hx hxZImpl
  have hValuePos_26 : 0 ≤ aevalIdentity_4 R.valuationSubringSubalgebra R.supp := by
    unfold aevalIdentity_4
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (R.valuationSubringSubalgebra p).expNonneg
  have hZ1 : 1 ≤ R.Z := by linarith [R.hZBound]
  have hAlgebraMapLeT : |subalgebraInProof.w.algebraMapInProof| ≤ R.Z := by
    rcases le_or_gt |subalgebraInProof.w.algebraMapInProof| 1 with h | h
    · linarith
    · calc |subalgebraInProof.w.algebraMapInProof| = |subalgebraInProof.w.algebraMapInProof| ^ 1 := (pow_one _).symm
        _ ≤ |subalgebraInProof.w.algebraMapInProof| ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        _ = subalgebraInProof.w.algebraMapInProof ^ 10 := Even.pow_abs (by decide) _
        _ ≤ R.Z := R.algebraMapLeS
  have hh : R.Z ^ (10 * primitiveElementConstantImpl + 100) ≤ subalgebraInProof.h :=
    le_trans (pow_le_pow_right₀ hZ1 (by omega)) R.hGamLeSubalgebra
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hsIImpl : Real.sqrt subalgebraInProof.I ≤ subalgebraInProof.I := by
    calc Real.sqrt subalgebraInProof.I ≤ Real.sqrt ((subalgebraInProof.I : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = subalgebraInProof.I := Real.sqrt_sq (by linarith)
  have hvImpl : subalgebraInProof.x ^ 6 * Real.sqrt subalgebraInProof.I ≤ R.Z := by
    calc subalgebraInProof.x ^ 6 * Real.sqrt subalgebraInProof.I ≤ subalgebraInProof.x ^ 6 * subalgebraInProof.x ^ a :=
          mul_le_mul_of_nonneg_left (le_trans hsIImpl subalgebraInProof.bMembership_3) (by positivity)
      _ = subalgebraInProof.x ^ ((6 : ℝ) + a) := by
          rw [Real.rpow_add hx0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.hANonneg])
      _ ≤ R.Z := realInProof_42
  exact algebraMapLeH C R.Z subalgebraInProof.h (aevalIdentity_4 R.valuationSubringSubalgebra R.supp) subalgebraInProof.x (Real.sqrt subalgebraInProof.I) subalgebraInProof.w.algebraMapInProof primitiveElementConstantImpl R.hZBound hAddLeZ_2 hx1 hxZImpl
    hValuePos_26 R.logHeightLeBound hAlgebraMapLeT hh (Real.sqrt_nonneg _) hvImpl

end ArtinLSeries
