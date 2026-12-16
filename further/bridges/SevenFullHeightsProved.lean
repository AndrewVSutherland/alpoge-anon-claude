import Statements.SevenFullHeights
import P.DiophantineApplications.PlaneOcticHeights.FourTermBoundsAndFermatCurves

namespace SevenFullHeightsProof

theorem isNondegenerateZeroSum_agree :
    @SevenFullHeights.IsNondegenerateZeroSum = @Arithmetic.LevelSeven.IsNondegenerateZeroSum := rfl
theorem count_agree : @SevenFullHeights.count = @Arithmetic.LevelSeven.Field.count := rfl
theorem octicQuartic_agree : @SevenFullHeights.octicQuartic = @Arithmetic.PlaneOctic.octicQuartic := rfl
theorem planeOctic_agree : @SevenFullHeights.planeOctic = @Arithmetic.PlaneOctic.planeOctic := rfl
theorem pairSwap_agree : @SevenFullHeights.pairSwap = @Arithmetic.PlaneOctic.pairSwap := rfl
theorem isOnOctic_agree : @SevenFullHeights.IsOnOctic = @Arithmetic.PlaneOctic.IsOnOctic := rfl
theorem isSevenFullOutside_agree :
    @SevenFullHeights.IsSevenFullOutside = @Arithmetic.PlaneOctic.IsSevenFullOutside := rfl
theorem sevenFullHeightBound_agree :
    SevenFullHeights.SevenFullHeightBound = Arithmetic.PlaneOctic.SevenFullHeightBound := rfl

theorem theoremProved : SevenFullHeights.Statement :=
  sevenFullHeightBound_agree.mpr Arithmetic.PlaneOctic.sevenFull_isOnOctic_or_logHeight_le

end SevenFullHeightsProof
