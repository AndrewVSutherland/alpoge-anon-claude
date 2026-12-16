import Statements.OcticEqualSums
import P.DiophantineApplications.PlaneOcticHeights.FourTermBoundsAndFermatCurves

namespace OcticEqualSumsProof

theorem octicEqualSumsFinite_agree :
    OcticEqualSums.OcticEqualSumsFinite = Arithmetic.PlaneOctic.OcticEqualSumsFinite := rfl

theorem theoremProved : OcticEqualSums.Statement :=
  octicEqualSumsFinite_agree.mpr Arithmetic.PlaneOctic.octicEqualSums_finite

end OcticEqualSumsProof
