module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsArg

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open Arithmetic.WittVectorMethod.Core NumberField

def NumberFieldIsGaloisCondition_11 : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : PrImpl L) (q : ℕ) (y : L),
  Over w q → (∀ h, ValuationCondition_2 w h → h y = y) → ∃ n : ℤ, pMemIdeal w q y = n

end Arithmetic.WittVectorMethod.BlowupSubstitution
