import P.MilnorWoodMethod.BranchedCoverFunctions.EventuallyAllContinuousOn
import P.MilnorWoodMethod.BranchedCoverFunctions.ExistsLogCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

open MeromorphicAtClosedBallMemNhdsTheory in
theorem measureInProof_18 : ArithmeticCondition_547 := by
  intro sh measureInProof_2 de X _ C k β e σ r hC h
  exact ⟨fun f i hf => differentiableOnInProof_4 sh hC h hf i,
    fun f hf => ⟨meromorphicAtInProof sh hC h, eventuallyAllContinuousOn sh hC h hf⟩,
    fun φ i hφ => existsLogCondition sh hC h hφ i, fun φ i hφ => existsLogCondition_2 sh hC h hφ i,
    (de X C k β e σ r hC h).1, (de X C k β e σ r hC h).2, measureInProof_2 X C k β e σ r hC h⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
