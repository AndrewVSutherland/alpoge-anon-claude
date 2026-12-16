import P.EffectiveFunctionFields.DivisorialForms.ValuationConditionLiftCondition
import P.BombieriLangHeights.GeneralTypeModels.BirationalData

namespace Arithmetic.MilnorWood.TupleHeightInequality
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

def LogCondition_18 (G : ℕ → ℕ) : Prop :=
  DivisorialModels.IsCMConditionIsAlgebraicCondition (fun g _ => G g) fun g _ d L => G g * (L / d + (1 + Real.log d) ^ G g)

def LiftHeightTransferCondition_7 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CompleteVarieties.IdealSheafHeights.CharZeroMvPolynomialCondition_7 → ∀ G G',
  Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → HeightTransferImpl.IsAlgClosedValuationSubringCondition G → CharZeroIntermediateFieldCondition_4.IsAlgClosedValuationSubringCondition_2 G → FamValuationSubringCondition_2 G'

def LiftLogConditionCondition_2 : Prop := PairForm.PairNumberFieldCondition → CoversAndRothBounds.NumberFieldFinitePlaceCondition → ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) →
  Lift G G' → SizeCalculus.ModelCondition G → FamAlgOfSizeCondition_3 G →
    (DivisorialModels.PairMvPolynomialCondition G₀ → ArithmeticCondition_195 G') ∧ (LogCondition_18 G₀ → LogCondition_32 G')

end Arithmetic.MilnorWood.TupleHeightInequality
