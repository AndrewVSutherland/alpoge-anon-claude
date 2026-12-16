module
public import P.SmallPlaneModels.ChartEquations.Isomorphic2

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

theorem TranscendentalTranscendentalMonic.irreducible {k L : Type} [Field k] [Field L] [Algebra k L] {x y : L} {G : k[X][Y]}
    (h : TranscendentalTranscendentalMonic x y G) : Irreducible G := by
  have := h.instFiniteDimensionalFractionRing
  have hirr : Irreducible (minpoly k⟮x⟯ y) := minpoly.irreducible (IsIntegral.of_finite k⟮x⟯ y)
  rw [h.minpolyEqAeval] at hirr
  exact h.monic.irreducible_of_irreducible_map _ _ hirr

end Arithmetic.CurveReduction
