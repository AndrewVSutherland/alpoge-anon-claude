import P.AbcPolynomialMethod.NumberFieldPlaces.ArithmeticCondition
import P.AbcPolynomialMethod.NumberFieldPlaces.ArithmeticCondition2

section

noncomputable section
namespace ExplicitBounds.PadicNormAbsoluteValueTheory.ZModPointsCondition
open Module AbcStatement Filter PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition

def surjectiveIffValuation (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

def NumberFieldPlaceCondition : Prop := (∀ w x, surjectiveIffValuation w x = elimPadicNorm w x) ∧ (∀ q, IsNonarchimedean (surjectiveIffValuation (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (elimPadicNorm w x)).Finite ∧ ∑ᶠ w,
    Real.log (elimPadicNorm w x) = 0 ∧ ∑ᶠ w, |Real.log (elimPadicNorm w x)| ≤ 2 * ht x

end ExplicitBounds.PadicNormAbsoluteValueTheory.ZModPointsCondition
