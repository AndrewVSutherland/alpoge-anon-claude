import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module modularFormCard

def cfInProof_2 (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + cfInProof F

def NumberFieldAbcStatementCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ varLocalHeight m ≤ ∑ i ∈ s, AbcStatement.ht (x i) + 2 * cfInProof_2 F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ varLocalHeight (y i) ≤ ∑ i ∈ s, AbcStatement.ht (x i) + 2 * cfInProof_2 F

def ArithmeticAllDegreesFormCondition_77 : Prop := NumberFieldFractionalIdealCondition → NumberFieldAbcStatementCondition

end Arithmetic.AllDegreesForm
