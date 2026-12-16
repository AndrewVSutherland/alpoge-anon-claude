import P.TranscendenceValuations.MordellLangCurves.AlgebraicClosureEval
import P.TranscendenceValuations.MordellLangCurves.Curves
set_option autoImplicit false

namespace EquationIffNonsingularOfEventuallyTheory
open FunctionFieldHeights

def IsAlgClosedCharZeroCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (f : ∀ i, MvPolynomialIsHomogeneousAlgebraic 1 (d i))
  (x : ι → Fin 2 → AlgebraicClosureCarrier) (W : Set (MvPolynomial (ι × Fin 2) AlgebraicClosureCarrier)), (∀ i, 2 ≤ d i) → (∀ i, x i ≠ 0) →
  (∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m) →
  GrpAlgebraicClosureTheory.IsEmbeddingRangeCondition {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun p => (f p.1).existsSubmoduleAnalyticAt (x p.1) (n p.1) p.2) A = 0}

end EquationIffNonsingularOfEventuallyTheory
