import P.MilnorWoodMethod.BranchedCoverFunctions.Slice

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

open SliceDifferentiableOnTheory in
theorem memCoeffMap : ArithmeticCondition_477 := fun logDetEqMax sh _ _ _ _ hU =>
  ⟨sliceNeZero logDetEqMax hU, fun _ ha => ⟨sliceInProof_5 sh hU ha, sliceIdentity_2 sh hU ha, fun _ => sliceInProof_13 sh hU ha,
    fun _ => sliceInProof_14 sh hU ha, fun _ => sliceInProof_10 sh hU ha, sliceInProof_11, sliceInProof_12⟩⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
