import P.AbcPolynomialMethod.WittCoordinatePolynomials.Place

section

noncomputable section
namespace Arithmetic.AdditivePointCondition_2
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

namespace ProjectiveVarietiesCondition_2
variable (g : ProjectiveVarietiesCondition_2 K n)
def heightImpl (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) /
    finrank ℚ K
end ProjectiveVarietiesCondition_2

end Arithmetic.AdditivePointCondition_2
