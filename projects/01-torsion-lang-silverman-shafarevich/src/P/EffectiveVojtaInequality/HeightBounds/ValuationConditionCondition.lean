module
public import P.EffectiveVojtaInequality.HeightBounds.SystemLeadCondition
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
public import P.EffectiveVojtaInequality.HeightBounds.PderivCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.PderivCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.valuationInProof Arithmetic.V.EffectiveForm

def ValuationConditionCondition_40 : Prop := SystemLeadCondition_10 → ∀ (G : ℕ → ℕ) (d : ℕ), ValuationCondition G → SystemLeadCondition_12 G →
  MvPolynomialCardCondition_16 d (fun n => G (n + d)) (fun n => G (n + d))

end Arithmetic.Variants.ExplicitInequalities.PderivCondition
