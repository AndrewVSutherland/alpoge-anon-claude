module
public import P.AbcRelativeForms.PlaceDeformations.ArithmeticRelativeFormCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
open Polynomial NumberField Arithmetic.One Arithmetic.WittVectorMethod.NumberFieldSide

def NumberFieldAbsoluteValueCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def ArithmeticVariantsCondition_26 : Prop :=
  MvPolynomialFactorialCondition → NumberFieldCharZeroCondition_3 → CharZeroIsAlgClosedCondition_19 → CharZeroIsAlgClosedCondition_18 → NumberFieldAbsoluteValueCondition_3 → NumberFieldAbsoluteValueCondition

theorem fIdentityArithmetic (hE : NumberFieldAbsoluteValueCondition_3) (hB : ArithmeticVariantsCondition_26) : ArithmeticRelativeFormCondition_10 :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end Arithmetic.Variants.Toolkit.SymbolBound
