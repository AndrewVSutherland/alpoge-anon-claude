import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.MordellLangCurves.AlgebraicNumbers
import P.TranscendenceValuations.MordellLangCurves.AlgebraicClosureCondition
import P.TranscendenceValuations.ValuationHeightBounds.DetLogIff
import P.TranscendenceValuations.MordellLangCurves.FoundationsLemmas
import P.TranscendenceValuations.UltraproductPlaces.Trans
import P.TranscendenceValuations.MordellLangCurves.Cone
import P.TranscendenceValuations.MordellLangCurves.MvPolynomial2
import P.TranscendenceValuations.MordellLangCurves.AddSubmonoidSquarefreeCondition
import P.TranscendenceValuations.MordellLangCurves.ArithmeticCondition
set_option autoImplicit false
open Polynomial Filter IntermediateField FunctionFieldHeights
open scoped ENNReal
noncomputable section
namespace GrpAlgebraicClosureTheory

def affineHeightEqLogHeight (a : AlgebraicNumbersImpl) : ℝ := ValuationHeightToolkit.affineHeightImpl ![1, a]

def ValuationSubringIdealCondition : Prop := ∀ (E L : Type) [Field E] [Algebra AlgebraicNumbersImpl E] [IrreducibleSubmoduleCondition AlgebraicNumbersImpl E] [Field L] [Algebra AlgebraicNumbersImpl L] [IrreducibleSubmoduleCondition AlgebraicNumbersImpl L]
  (φ : E →ₐ[AlgebraicNumbersImpl] L) (w : PlaceImpl AlgebraicNumbersImpl L),
  (∀ s : Set L, φ.fieldRange ⊔ adjoin AlgebraicNumbersImpl s = ⊤ → (∀ a ∈ s, ∀ n : ℤ, ∃ b, w.WithTopCondition (a - φ b) n) → comapDistinct φ w = 1) ∧
  (comapDistinct φ w = 1 → ∀ (a : L) (n : ℤ), ∃ b, w.WithTopCondition (a - φ b) n) ∧
  ∀ (F : AlgebraicNumbersImpl[X]) (x x' : L), 1 ≤ F.natDegree → aeval x F = aeval x' F → adjoin AlgebraicNumbersImpl {x, x'} = ⊤ → w.valuationIdentity x < 0 → w.valuationIdentity x = -1

end GrpAlgebraicClosureTheory
