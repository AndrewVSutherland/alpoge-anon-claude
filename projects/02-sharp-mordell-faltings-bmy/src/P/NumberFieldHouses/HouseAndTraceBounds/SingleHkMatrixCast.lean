import P.NumberFieldHouses.HouseAndTraceBounds.NumberFieldHouseCondition
import P.NumberFieldHouses.HouseAndTraceBounds.EuclideanSpaceWithLp
import P.NumberFieldHouses.HouseAndTraceBounds.SubmoduleLinearMap
import P.NumberFieldHouses.HouseAndTraceBounds.SingleHk
import P.NumberFieldHouses.HouseAndTraceBounds.MatrixCast

namespace Arithmetic.AllDegreesForm

theorem singleHkMatrixCast : MatrixMulVecCondition :=
  euclideanSpaceWithLp submoduleLinearMap singleHk
    matrixCast_9

end Arithmetic.AllDegreesForm
