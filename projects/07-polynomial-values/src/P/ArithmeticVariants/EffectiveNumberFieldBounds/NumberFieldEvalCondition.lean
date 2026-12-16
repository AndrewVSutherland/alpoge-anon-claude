module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationIdentityEvalTaylorCondition

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData
open Polynomial NumberField Height Module

open Classical in
def NumberFieldSeparableCondition : Prop := ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin M → F), (arithmeticFrame b).Separable →
    (∑ᶠ w : FinitePlace F, if IsSmoothIsSaturatedCondition N (arithmeticFrame b) w then 0 else Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      C * (∑ j, logHeight₁ (b j) + finrank ℚ F)

def NumberFieldEvalCondition : Prop := ∀ M N : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F)
  (t y : F), y ^ N = (arithmeticFrame b).eval t →
    logHeight₁ y ≤ M * logHeight₁ t + ∑ j, logHeight₁ (b j) + C * finrank ℚ F

end Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData
