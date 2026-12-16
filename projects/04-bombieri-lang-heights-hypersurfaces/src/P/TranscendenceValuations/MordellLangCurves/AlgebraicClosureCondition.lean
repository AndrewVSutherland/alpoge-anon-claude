import P.TranscendenceValuations.MordellLangCurves.AlgebraicClosureEval
set_option autoImplicit false
namespace GrpAlgebraicClosureTheory

def PolynomialMvPolynomialCondition_37 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)), (∀ i, 2 ≤ (f i).natDegree) →
  (∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (f i).natDegree ^ a = (f j).natDegree ^ b) →
  IsEmbeddingRangeCondition {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n i] (x i)) A = 0}

def AlgebraicClosureCondition_5 : Prop := PolynomialMvPolynomialCondition_37 (AlgebraicClosure ℚ)

end GrpAlgebraicClosureTheory
