import Statements.SevenFullSums
import P.DiophantineApplications.PlaneOcticHeights.FourTermBoundsAndFermatCurves

namespace SevenFullSumsProof

theorem isNondegenerateZeroSum_agree :
    @SevenFullSums.IsNondegenerateZeroSum = @Arithmetic.LevelSeven.IsNondegenerateZeroSum := rfl
theorem ellipticAffinePoints_agree :
    @SevenFullSums.ellipticAffinePoints = @Arithmetic.PlaneOctic.ellipticAffinePoints := rfl
theorem isSevenFullOutside_agree :
    @SevenFullSums.IsSevenFullOutside = @Arithmetic.PlaneOctic.IsSevenFullOutside := rfl
theorem sevenFullSumsInfiniteIff_agree :
    SevenFullSums.SevenFullSumsInfiniteIff = Arithmetic.PlaneOctic.SevenFullSumsInfiniteIff := rfl

theorem theoremProved : SevenFullSums.Statement :=
  sevenFullSumsInfiniteIff_agree.mpr Arithmetic.PlaneOctic.sevenFullSums_infinite_iff

end SevenFullSumsProof
