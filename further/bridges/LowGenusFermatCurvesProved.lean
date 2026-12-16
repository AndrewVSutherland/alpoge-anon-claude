import Statements.LowGenusFermatCurves
import P.DiophantineApplications.PlaneOcticHeights.FourTermBoundsAndFermatCurves

namespace LowGenusFermatCurvesProof

theorem isCurveFunctionField_agree :
    @LowGenusFermatCurves.IsCurveFunctionField = @Arithmetic.PadicValuationGraphs.IsCurveFunctionField := rfl
theorem regularDifferentials_agree :
    @LowGenusFermatCurves.regularDifferentials = @Arithmetic.PadicValuationGraphs.regularDifferentials := rfl
theorem functionFieldGenus_agree :
    @LowGenusFermatCurves.functionFieldGenus = @Arithmetic.PadicValuationGraphs.functionFieldGenus := rfl
theorem pairSwap_agree : @LowGenusFermatCurves.pairSwap = @Arithmetic.PlaneOctic.pairSwap := rfl
theorem isNonconstantTuple_agree :
    @LowGenusFermatCurves.IsNonconstantTuple = @Arithmetic.PlaneOctic.IsNonconstantTuple := rfl
theorem homogeneousZeroLocus_agree :
    @LowGenusFermatCurves.homogeneousZeroLocus = @Arithmetic.PlaneOctic.homogeneousZeroLocus := rfl
theorem lowGenusCurves_agree : @LowGenusFermatCurves.lowGenusCurves = @Arithmetic.PlaneOctic.lowGenusCurves := rfl
theorem isOnPairedLine_agree : @LowGenusFermatCurves.IsOnPairedLine = @Arithmetic.PlaneOctic.IsOnPairedLine := rfl
theorem isOnQuadricPair_agree :
    @LowGenusFermatCurves.IsOnQuadricPair = @Arithmetic.PlaneOctic.IsOnQuadricPair := rfl
theorem fermatLines_agree : @LowGenusFermatCurves.fermatLines = @Arithmetic.PlaneOctic.fermatLines := rfl
theorem octicExtraCurves_agree :
    @LowGenusFermatCurves.octicExtraCurves = @Arithmetic.PlaneOctic.octicExtraCurves := rfl
theorem lowGenusFermatClassification_agree :
    LowGenusFermatCurves.LowGenusFermatClassification = Arithmetic.PlaneOctic.LowGenusFermatClassification := rfl
theorem fermatCurveCounts_agree :
    LowGenusFermatCurves.FermatCurveCounts = Arithmetic.PlaneOctic.FermatCurveCounts := rfl

theorem theoremProved : LowGenusFermatCurves.Statement := by
  unfold LowGenusFermatCurves.Statement
  rw [lowGenusFermatClassification_agree, fermatCurveCounts_agree]
  exact Arithmetic.PlaneOctic.lowGenusFermatCurves_classification

end LowGenusFermatCurvesProof
