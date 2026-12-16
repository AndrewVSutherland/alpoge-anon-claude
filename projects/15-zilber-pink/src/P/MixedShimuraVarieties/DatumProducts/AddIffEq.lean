import P.MixedShimuraVarieties.DatumProducts.EquivSumSumSumComm
import P.MixedShimuraVarieties.DatumProducts.AddIffAddCases

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open Matrix Complex SiegelModularVarieties

variable {g₁ r₁ g r : ℕ}

theorem addIffEq (h4 : DetMatrixCondition) (s : Pt (g₁ + r₁)) (T : Pt (g + r)) (hX : boundedDegreeMembership s T ∈ detEqUniv (g₁ + g) (r₁ + r)) :
    grImpl (boundedDegreeMembership s T) = rootMultiplicityEqD (grImpl s) (grImpl T) :=
  fromRowsEq h4 ((addIff_5 s T).1 hX).1 ((addIff_5 s T).1 hX).2 hX

end OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
