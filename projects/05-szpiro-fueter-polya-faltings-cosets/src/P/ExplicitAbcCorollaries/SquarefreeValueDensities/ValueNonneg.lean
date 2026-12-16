module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatDegreeCastRingHomCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial NumberField IsDedekindDomain

namespace NumberFieldArithmeticCondition

variable {F : Type} [Field F] [NumberField F]

theorem logNonneg_8 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have h : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem valueNonneg_356 (g : (𝓞 F)[X]) (x : F) : 0 ≤ heightOneSpectrumValuation_19 g x :=
  div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => logNonneg_8 v) (Nat.cast_nonneg _)

theorem logDiscrNonneg_2 : 0 ≤ Arithmetic.modularFormCard.logDiscr F := by
  unfold Arithmetic.modularFormCard.logDiscr
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact add_nonneg zero_le_one (Real.log_nonneg h)

theorem yEqFinsupp (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

end NumberFieldArithmeticCondition

theorem valueNonneg_217 : NumberFieldArithmeticCondition := fun _ _ _ =>
  ⟨NumberFieldArithmeticCondition.valueNonneg_356, NumberFieldArithmeticCondition.logDiscrNonneg_2, NumberFieldArithmeticCondition.yEqFinsupp⟩

end Arithmetic.PolynomialAbcCorollaries
