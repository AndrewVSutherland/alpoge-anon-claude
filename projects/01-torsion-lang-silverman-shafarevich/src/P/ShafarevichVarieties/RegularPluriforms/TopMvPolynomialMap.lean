import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.RangeEqIdeal

namespace ProjectiveVarieties.B

theorem topMvPolynomialMap_4 : RingsProductRootAdaptData → CharZeroTrdegCondition :=
  fun _ _ _ _ _ _ _ _ _ τ _ ⟨_, _, _, top, h⟩ => ContainsSpecialLinearCardCondition_11.rangeEqIdeal _ (fun i => ⟨.X i, MvPolynomial.aeval_X τ i⟩) top h

end ProjectiveVarieties.B
