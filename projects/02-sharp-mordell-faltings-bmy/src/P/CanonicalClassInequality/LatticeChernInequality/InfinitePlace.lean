import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem infinitePlaceInProof_13 : CardConditionSchemeSettingCondition := by
  intro ρ
  refine ⟨⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)ᵒᵈ), fun i j => ?_⟩,
    ⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)), fun i j => ?_⟩⟩
  · exact (Finsupp.Lex.single_lt_iff (α := (Fin ρ)ᵒᵈ)
      (a := OrderDual.toDual j) (b := OrderDual.toDual i)).trans OrderDual.toDual_lt_toDual
  · change toLex (Finsupp.single i 1) < toLex (Finsupp.single j 1) ↔ j < i
    exact Finsupp.Lex.single_lt_iff

end Arithmetic.Parshin.LatticeChernInequality
