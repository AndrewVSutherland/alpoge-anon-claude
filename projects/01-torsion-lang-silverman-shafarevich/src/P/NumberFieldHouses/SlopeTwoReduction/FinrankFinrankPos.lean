import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace NumberFieldNormFinrankCondition

variable {F : Type} [Field F] [NumberField F]

theorem normEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic.intLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := Arithmetic.F.NormEqProdEmbeddingsHxyTheory.absNormBound x hx
  unfold Arithmetic.intLogHeight
  rw [max_eq_right h1]

theorem logEqFinrank (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * normFinrank x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank
  rw [normEqInfinitePlace x hx, mul_div_cancel₀ _ hd.ne']

theorem arithmeticEqLog_2 (x : 𝓞 F) (hx : x ≠ 0) :
    normFinrank x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold normFinrank
  rw [normEqInfinitePlace x hx]

end NumberFieldNormFinrankCondition

open NumberFieldNormFinrankCondition in
theorem finrankFinrankPos_5 : NumberFieldNormFinrankCondition := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (Arithmetic.F.finrankBoundFinrankNonneg F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, logEqFinrank x hx⟩
  · rw [arithmeticEqLog_2 x hx]
    exact div_nonneg hlo hd.le
  · rw [arithmeticEqLog_2 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [arithmeticEqLog_2 x hx, arithmeticEqLog_2 y hy, arithmeticEqLog_2 (x * y) (mul_ne_zero hx hy), ← add_div, map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [arithmeticEqLog_2 x hx, arithmeticEqLog_2 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow, Real.log_pow,
      mul_div_assoc]

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
