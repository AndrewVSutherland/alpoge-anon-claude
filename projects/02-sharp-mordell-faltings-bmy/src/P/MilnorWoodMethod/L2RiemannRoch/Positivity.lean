import P.ArithmeticHyperbolicity.AnalyticStepProofs.GreenWeak
import P.MilnorWoodMethod.BranchedCoverFunctions.Filter
import P.MilnorWoodMethod.L2SliceExtension.Filter
import P.MilnorWoodMethod.L2RiemannRoch.Filter
import P.MilnorWoodMethod.BoundedCocycles.Filter
import P.MilnorWoodMethod.VolumePositivity.Filter

namespace Arithmetic.MilnorWood

theorem bGt : ModelCondition := BranchedCoverAnalysis.filterInProof_2.bGt locInProof_2

theorem groupInProof : EtaleCoordinatesCoordConstPrimesData := (L2Extension.filterInProof_2.topBGt bGt).1

theorem filterTopBGt : TopologicalSpaceCharpolyIdentity := (L2Extension.filterInProof_2.topBGt bGt).2

theorem cardEqGenus : GeneratorsCondition := CountImpl.filterInProof_2.top bGt groupInProof filterTopBGt

theorem orderFilter_2 : EtaleCoordinatesCharZeroCondition := Order.bGtNormalForm Order.filterInProof_2 bGt

theorem positivity : PositivityImpl := VolumePositivity.filterInProof_2.top bGt cardEqGenus groupInProof filterTopBGt orderFilter_2

end Arithmetic.MilnorWood
