import P.AbcPolynomialMethod.NumberFieldAbcTriples.NumberFieldMaxCondition
import P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticLeLog
import P.AbcPolynomialMethod.PowerBasisCoordinates.MvPolynomialDistinct
import P.AbcPolynomialMethod.PowerBasisCoordinates.MonicEqPolynomial
import P.AbcPolynomialMethod.PowerBasisCoordinates.ExistsPolynomial

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open NumberField Module
open DiscrNeZeroZsmulEqMulTheory (explicitBounds_13 NumberFieldPolynomialFinrankEqNull existsPolynomial_4)

theorem existsPolynomial (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      NumberFieldPolynomialFinrankEqNull F d θ f Δ co :=
  existsPolynomial_4 F d hd

theorem mNeArithmetic_2 (d : ℕ) : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 →
      ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ Arithmetic.intLogHeight m + C * Arithmetic.modularFormCard.logDiscr F := by
  refine ⟨2 * d * explicitBounds_13 d + d, fun F _ _ hd x m hm => ?_⟩
  obtain ⟨θ, _, Δ, co, hT⟩ := existsPolynomial F d hd
  have hθ : Arithmetic.modularFormCard.varLocalHeight θ ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F :=
      hT.lBound_3
  have hMulNeMulNeZero_2 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set z : 𝓞 F := ∑ a : Fin d, (co x a / (Δ * m)) • θ ^ (a : ℕ)
  refine ⟨x - m * z, ⟨z, by ring⟩, ?_⟩
  have key : (x - m * z) * Δ = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    simp_rw [Int.emod_def, sub_smul, Finset.sum_sub_distrib, ← hT.mulEqSupport x]
    simp only [z, sub_mul, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul]
    rw [mul_comm x]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  have htermImpl : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      Arithmetic.modularFormCard.varLocalHeight ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ Arithmetic.intLogHeight Δ + Arithmetic.intLogHeight m + d * Arithmetic.modularFormCard.varLocalHeight θ := by
    intro a _
    have hr : Arithmetic.intLogHeight (co x a % (Δ * m)) ≤ Arithmetic.intLogHeight (Δ * m) := by
      refine unfoldLogLeLogLe ?_
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ hMulNeMulNeZero_2)]
      exact_mod_cast (Int.emod_lt _ hMulNeMulNeZero_2).le
    have hpowImpl : (a : ℝ) * Arithmetic.modularFormCard.varLocalHeight θ ≤ d * Arithmetic.modularFormCard.varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (valueNonneg_7 θ)
    linarith [addBound_42 (co x a % (Δ * m)) (θ ^ (a : ℕ)), arithmeticBound Δ m,
      ExplicitBounds.AbsNormFinrankPosTheory.powLeMul θ a]
  have hsum := sumLeLog _ _ (by positivity [valueNonneg_15 Δ, valueNonneg_15 m, valueNonneg_7 θ]) htermImpl
  rw [← key, Finset.card_univ, Fintype.card_fin] at hsum
  have hdivImpl := ExplicitBounds.AbsNormFinrankPosTheory.arithmeticBound_3 (x - (m : 𝓞 F) * z) (Δ : 𝓞 F)
    (Int.cast_ne_zero.mpr hT.ne_zero)
  rw [hd, ExplicitBounds.AbsNormFinrankPosTheory.arithmeticEqLog] at hdivImpl
  have hΔ : Arithmetic.intLogHeight Δ ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F :=
      hT.hArithmeticBound
  have hD : 1 ≤ Arithmetic.modularFormCard.logDiscr F := oneBound_5
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [valueNonneg_15 Δ, mul_le_mul_of_nonneg_left hΔ hd0Impl, mul_le_mul_of_nonneg_left hθ hd0Impl]

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
