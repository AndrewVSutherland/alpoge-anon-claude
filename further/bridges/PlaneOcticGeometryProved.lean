import Statements.PlaneOcticGeometry
import P.DiophantineApplications.PlaneOcticHeights.FourTermBoundsAndFermatCurves

namespace PlaneOcticGeometryProof

theorem octicQuartic_agree : @PlaneOcticGeometry.octicQuartic = @Arithmetic.PlaneOctic.octicQuartic := rfl
theorem planeOctic_agree : @PlaneOcticGeometry.planeOctic = @Arithmetic.PlaneOctic.planeOctic := rfl
theorem pairSwap_agree : @PlaneOcticGeometry.pairSwap = @Arithmetic.PlaneOctic.pairSwap := rfl
theorem ellipticAffinePoints_agree :
    @PlaneOcticGeometry.ellipticAffinePoints = @Arithmetic.PlaneOctic.ellipticAffinePoints := rfl
theorem octicParam_agree : @PlaneOcticGeometry.octicParam = @Arithmetic.PlaneOctic.octicParam := rfl
theorem planeOcticParametrization_agree :
    PlaneOcticGeometry.PlaneOcticParametrization = Arithmetic.PlaneOctic.PlaneOcticParametrization := rfl
theorem octicParamBirational_agree :
    PlaneOcticGeometry.OcticParamBirational = Arithmetic.PlaneOctic.OcticParamBirational := rfl
theorem planeOcticIrreducible_agree :
    PlaneOcticGeometry.PlaneOcticIrreducible = Arithmetic.PlaneOctic.PlaneOcticIrreducible := rfl

theorem theoremProved : PlaneOcticGeometry.Statement := by
  unfold PlaneOcticGeometry.Statement
  rw [planeOcticParametrization_agree, octicParamBirational_agree, planeOcticIrreducible_agree]
  exact Arithmetic.PlaneOctic.planeOctic_geometry

end PlaneOcticGeometryProof
