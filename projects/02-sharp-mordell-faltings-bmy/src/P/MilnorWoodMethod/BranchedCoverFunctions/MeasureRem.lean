import P.MilnorWoodMethod.BranchedCoverFunctions.DimIdentity
import P.MilnorWoodMethod.BranchedCoverFunctions.DimIdentity2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

theorem measureRem : ArithmeticGenusCondition_3 := by
  intro sh measureInProof_2 co rem ch cm n X _ U V J hU h
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  have transcendentalAlgebraMap_9 : ∀ B, U.LinearIndependentCondition B → V.LinearIndependentCondition B := fun B ⟨r, W, hW, hB⟩ =>
    ⟨r, W, fun i => h.2.2.2.1 _ (hW i), fun x hx => hB x (sepSubsetSubset h hx)⟩
  refine ⟨hV, transcendentalAlgebraMap_9, fun φ hφ => Submodule.span_mono transcendentalAlgebraMap_9 hφ, fun X' _ π d hπ => ?_⟩
  obtain ⟨hπ', -, -, hm⟩ := hc X' π d hπ
  have r := RemContinuousWithinAtTheory.pullInProof_12 sh co ch cm hU h hπ
  exact ⟨hπ', fun f hf => r.differentiableAtGtTop hf, hm, r.matrixEqRange, fun φ hφ => ⟨fun f hf => r.mulIdentity_684 sh rem hφ hf,
    fun f hf => r.existsEqOn sh rem hφ hf, r.dimIdentity_25 sh measureInProof_2 rem hφ, r.dimIdentity_15 sh measureInProof_2 rem hφ⟩⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
