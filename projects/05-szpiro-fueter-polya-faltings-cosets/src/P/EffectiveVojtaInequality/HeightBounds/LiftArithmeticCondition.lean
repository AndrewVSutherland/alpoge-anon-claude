module
public import P.EffectiveVojtaInequality.HeightBounds.ArithmeticVariants
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.PderivCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.valuationInProof Arithmetic.V.EffectiveForm

def LiftArithmeticCondition : Prop := SystemOrderReductionHypotheses → ∀ G G' : ℕ → ℕ, Lift G G' → Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.MvPolynomialCardCondition_24 G →
  Arithmetic.V.EffectiveForm.HeightBounds.SystemLeadCondition_4 G → Arithmetic.V.EffectiveForm.HeightBounds.SystemLeadCondition G → SystemLeadCondition_12 G'

end Arithmetic.Variants.ExplicitInequalities.PderivCondition
