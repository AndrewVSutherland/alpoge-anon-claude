module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ScMulDivCancelRightTheory

theorem subalgebraBound_12 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    subalgebraInProof.x ^ a ≤ R.Z ∧
      subalgebraInProof.x ^ (-A) * Real.sqrt subalgebraInProof.N + subalgebraInProof.N * (R.sc'.e * R.sc'.T ^ 2) ≤
        2 * subalgebraInProof.x ^ (-12 : ℝ) * Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ⟨1, fun subalgebraInProof R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := hx
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  have hA := R.rBound_4
  have hq1Impl : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le)
  have hP0 : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hTensorProductEqAlgebraMap : subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z := by
    have := R.hCardLeZ
    nlinarith
  have hZImpl := R.hZBound
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hTensorProductEqAlgebraMap, ?_⟩
  have hN : (subalgebraInProof.N : ℝ) ≤ subalgebraInProof.x * subalgebraInProof.I := by
    have h1 : (Finset.univ : Finset (Fin subalgebraInProof.N)).card =
        ∑ b : Fin subalgebraInProof.I, (Finset.univ.filter fun ν => subalgebraInProof.detEqFromCols ν = b).card :=
      Finset.card_eq_sum_card_fiberwise (by intro _ _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    push_cast
    calc ∑ b : Fin subalgebraInProof.I, ((Finset.univ.filter fun ν => subalgebraInProof.detEqFromCols ν = b).card : ℝ)
        ≤ ∑ _b : Fin subalgebraInProof.I, subalgebraInProof.x := Finset.sum_le_sum fun b _ => subalgebraInProof.hUnivLeX b
      _ = subalgebraInProof.x * subalgebraInProof.I := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsN : Real.sqrt subalgebraInProof.N ≤ Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) := Real.sqrt_le_sqrt hN
  set s := Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) with hs
  set t := Real.sqrt (subalgebraInProof.N : ℝ) with ht
  have ht0Impl : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have httImpl : t * t = subalgebraInProof.N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hxm : 0 ≤ subalgebraInProof.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxA : subalgebraInProof.x ^ (-A) ≤ subalgebraInProof.x ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have t1 : subalgebraInProof.x ^ (-A) * t ≤ subalgebraInProof.x ^ (-12 : ℝ) * s := mul_le_mul hxA hsN ht0Impl hxm
  have hT' := R.sc'.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < R.sc'.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ R.sc'.T := by linarith
  have hcTImpl : gam_2 ≠ 0 := by
    rintro rfl
    rw [R.hScEqGam, pow_zero] at hT'
    norm_num at hT'
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.hScEqGam]
    exact le_self_pow₀ (by linarith) hcTImpl
  have hAlgebraMapEqBy_3 : 0 < R.Z := by linarith
  have hPowEqPowPos_28 : 0 < R.Z ^ 2 := pow_pos hAlgebraMapEqBy_3 2
  have hEBound : R.sc'.e * R.sc'.T ^ 2 ≤ 1 / R.Z ^ 2 := by
    rw [R.e'_eq, inv_mul_eq_div, div_le_div_iff₀ (pow_pos hLtOfLtOfLeIdentity _) hPowEqPowPos_28]
    have h4 : R.sc'.T ^ 4 ≤ R.sc'.T ^ R.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof R.hMatrixBound_6
    have hZ2 : R.Z ^ 2 ≤ R.sc'.T ^ 2 := pow_le_pow_left₀ hAlgebraMapEqBy_3.le hZT 2
    calc R.sc'.T ^ 2 * R.Z ^ 2 ≤ R.sc'.T ^ 2 * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_left hZ2 (pow_pos hLtOfLtOfLeIdentity _).le
      _ = R.sc'.T ^ 4 := by ring
      _ ≤ 1 * R.sc'.T ^ R.matrixInProof_11 := by rw [one_mul]; exact h4
  have hNa := subalgebraInProof.expBound_3
  have hPowEqOneLeRpow : 1 ≤ subalgebraInProof.x ^ a := Real.one_le_rpow hx1 ha
  have heightLogHeight : t ≤ 2 * subalgebraInProof.x ^ a := by nlinarith [sq_nonneg (t - 1)]
  have hkeyImpl : 2 * subalgebraInProof.x ^ a ≤ subalgebraInProof.x ^ (-12 : ℝ) * R.Z ^ 2 := by
    have e1 : subalgebraInProof.x ^ (-12 : ℝ) * subalgebraInProof.x ^ (4 * (a + 30)) = subalgebraInProof.x ^ (4 * (a + 30) - 12) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have h2 : subalgebraInProof.x ^ a ≤ subalgebraInProof.x ^ (4 * (a + 30) - 12) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hZ2 : 100 * subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z ^ 2 := by nlinarith
    calc 2 * subalgebraInProof.x ^ a ≤ 100 * subalgebraInProof.x ^ (4 * (a + 30) - 12) := by linarith
      _ = subalgebraInProof.x ^ (-12 : ℝ) * (100 * subalgebraInProof.x ^ (4 * (a + 30))) := by rw [← e1]; ring
      _ ≤ subalgebraInProof.x ^ (-12 : ℝ) * R.Z ^ 2 := mul_le_mul_of_nonneg_left    hZ2 hxm
  have t2 : (subalgebraInProof.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ subalgebraInProof.x ^ (-12 : ℝ) * s := by
    calc (subalgebraInProof.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ subalgebraInProof.N * (1 / R.Z ^ 2) :=
          mul_le_mul_of_nonneg_left hEBound (Nat.cast_nonneg _)
      _ = t * t / R.Z ^ 2 := by rw [httImpl]; ring
      _ ≤ s * (subalgebraInProof.x ^ (-12 : ℝ) * R.Z ^ 2) / R.Z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hsN (heightLogHeight.trans hkeyImpl) ht0Impl hs0) hPowEqPowPos_28.le
      _ = subalgebraInProof.x ^ (-12 : ℝ) * s := by rw [mul_div_assoc, mul_div_cancel_right₀ _ hPowEqPowPos_28.ne']; ring
  linarith

end ScMulDivCancelRightTheory

end ArtinLSeries
