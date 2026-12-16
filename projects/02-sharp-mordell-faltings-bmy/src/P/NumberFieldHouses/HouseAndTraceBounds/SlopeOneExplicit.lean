import P.NumberFieldHouses.HouseAndTraceBounds.SlopeTwoExplicit
import P.NumberFieldHouses.SlopeTwoReduction.SlopeOneExplicit

namespace Arithmetic.Flat

theorem slopeOneExplicit : SlopeOneExplicit :=
  One.slopeOneExplicit_3 arithmeticFlat_4 conductorElement SlopeTwoReduction.filterInProof_2.finrankCastPos

theorem allDegreesFormBoundedDegree : AllDegreesForm.BoundedDegree.InequalityFixedDegree := One.allDegreesFormBoundedDegree_2 slopeOneExplicit

end Arithmetic.Flat
