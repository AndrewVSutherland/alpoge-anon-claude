module
public import P.EffectiveVojtaInequality.HeightBounds.ArithmeticVariants

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.PderivCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.valuationInProof

def SystemLeadCondition_10 : Prop := ∀ (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ), 0 < ε → 1 ≤ e → 0 ≤ C →
  (∀ lead, S.InlLeadCondition_2 lead → NumberFieldFinrankCondition_241 S lead d ε e C) → Arithmetic.V.PderivCondition.NumberFieldFinrankCondition_5 S d ε e C

end Arithmetic.Variants.ExplicitInequalities.PderivCondition
