module
public import P.DiophantineApplications.CurveFunctionFields.PlaneModel

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open NumberField Module Polynomial Corollaries.Curves

def CorollariesCurvesCondition_25 : Prop := ∀ (F K K' : Type) [Field F] [Field K] [Algebra F K] [Field K'] [Algebra F K']
  (G : F[X][X]) (t y : K) (t' y' : K'), Corollaries.Curves.IsModel G t y → Corollaries.Curves.IsModel G t' y' →
    Nonempty (K ≃ₐ[F] K')

def NumberFieldAbcStatementCondition_9 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ H : ℝ, {a : F | AbcStatement.ht a ≤ H}.Finite) →
  ∀ (n : ℕ) (H : ℝ), {G : F[X][X] | DegreeLe G n ∧ height G ≤ H}.Finite

def ArithmeticCondition_311 : Prop := NumberFieldFinrankCondition_67 → NumberFieldFinrankCondition_253 → NumberFieldAbcStatementCondition_9 → CorollariesCurvesCondition_25 → NumberFieldGenusCondition_6

def TopologicalSpaceSpaceCondition_3 : Prop := ∀ n : ℕ, ∃ γ : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (G : F[X][X]) (t y : K), IsCurveFunctionField F K → Corollaries.Curves.IsModel G t y → DegreeLe G n → Corollaries.Curves.functionFieldGenus F K ≤ γ

def CharZeroCorollariesCondition_2 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X])
  (t y : K), IsCurveFunctionField F K → Corollaries.Curves.IsModel G t y → G.IsPrimitive → ∀ a b : F, G.evalEval a b = 0 →
    (derivative G).evalEval a b ≠ 0 → ∃ O ∈ pointsImpl F K, t ∈ O ∧ y ∈ O ∧
      O.valuation (t - algebraMap F K a) < 1 ∧ O.valuation (y - algebraMap F K b) < 1

def CharZeroCorollariesCondition_3 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X]) (t y : K)
  (n : ℕ), Corollaries.Curves.IsModel G t y → DegreeLe G n → G.IsPrimitive →
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}.encard ≤ n ^ 2 * (2 * n - 1)

def ArithmeticCondition_79 : Prop := NumberFieldFinrankCondition_33 → TopologicalSpaceSpaceCondition_3 → CharZeroCorollariesCondition_2 → CharZeroCorollariesCondition_3 → NumberFieldFinrankCondition_63

end Arithmetic.CurveFunctionFields
