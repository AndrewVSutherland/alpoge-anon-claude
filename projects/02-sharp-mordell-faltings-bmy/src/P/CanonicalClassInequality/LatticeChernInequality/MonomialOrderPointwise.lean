import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem logInProof_28 : ArithmeticAbelianHeightsCondition_5 := by
  intro hB L Ω K _ _ _ _ _ t x _ hx S
  have hM := hB.2.mean Ω K x hx
  obtain ⟨N, -, hS, -⟩ := hM.level GenElimCondition.numberFieldEqOne (insert x S)
  have hC : IrreducibleSubmoduleCondition Ω N.1 := (hM.maximalIdealEqLog N).1
  refine ⟨N.1.restrictScalars Ω, hC, hS x (Finset.mem_insert_self x S), fun s hs => ?_⟩
  exact hS s (Finset.mem_insert_of_mem hs)

end Arithmetic.Parshin.LatticeChernInequality
