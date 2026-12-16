module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition7

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition
open NumberField Module Polynomial AbcStatement Corollaries.Curves

def CharZeroDegreeLeCondition_2 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (G : k[X][X]) (t y : K), IsCurveFunctionField k K → IsModel G t y → DegreeLe G n →
    (pointsImpl k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (pointsImpl k K).encard + c) ∧ functionFieldGenus k K ≤ c

def ArithmeticCondition_614 : Prop := CharZeroDegreeLeCondition_2 → NumberFieldFinrankCondition_20 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (∀ d, toAffinePoint_2 {d} fun C L => C * (1 + L)) → (∀ d, NumberFieldFinrankCondition_285 n {d} fun C L => C * (1 + L)) → NumberFieldGenusCondition_5

def UnivCondition_11 : Prop := CharZeroDegreeLeCondition_2 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (toAffinePoint_2 Set.univ fun C L => C * (1 + L)) → (NumberFieldFinrankCondition_285 n Set.univ fun C L => C * (1 + L)) → NumberFieldFinrankCondition_67

def ArithmeticCondition_637 : Prop := CharZeroDegreeLeCondition_2 → NumberFieldFinrankCondition_20 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (∀ d, toAffinePoint_2 {d} fun C L => L + C) → (∀ d, NumberFieldFinrankCondition_285 n {d} fun C L => L + C) → NumberFieldFinrankCondition_33

def ArithmeticCondition_625 : Prop := CharZeroDegreeLeCondition_2 → NumberFieldFinrankCondition_33 → NumberFieldFinrankCondition_63

end Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition
