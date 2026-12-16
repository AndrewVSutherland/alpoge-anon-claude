module
public import P.DiophantineApplications.AbcStatementSettings.PairIsAlgebraicCondition2
public import P.DiophantineApplications.AbcStatementSettings.PairIsAlgebraicCondition
public import P.DiophantineApplications.AbcStatementSettings.PairAlgebraicIndependentCondition2

@[expose] public section

namespace Arithmetic.V.BoundedDegreeImpl

open AbcStatement NumberField Height Module

def NumberFieldFinrankCondition_257 : Prop :=
  ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {z : F | logHeight₁ z ≤ B}.Finite ∧ {z : F | logHeight₁ z ≤ B}.ncard ≤ k

def PairConditionCondition_32 : Prop :=
  PairSubalgebraCondition_2 → PairMvPolynomialCondition_6 → PairMvPolynomialCondition_5 → PairErrCondition_3 → PairAlgebraicIndependentCondition_7 → PairIsAlgebraicCondition → NumberFieldLogHeightCondition_19 →
    NumberFieldFinrankCondition_257 → PairCondition_4 → PairAlgebraicIndependentCondition_9

end Arithmetic.V.BoundedDegreeImpl
