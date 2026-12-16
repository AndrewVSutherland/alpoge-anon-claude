import P.MilnorWoodMethod.BranchedCoverFunctions.FinProdFinEquivHW
import P.MilnorWoodMethod.BranchedCoverFunctions.TotalDegreeGt

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

open TopologicalSpaceInvApplyTheory in
theorem matrixHring : ArithmeticCondition_583 := by
  intro sh matrixInProof_6 fl n X _ U hU
  obtain ⟨hQ, hring, hcongrImpl, hchar⟩ := matrixInProof_6 n X U hU
  exact ⟨hQ, hring, hcongrImpl, hchar, fun f hf h => detIdentityPowPos fl hU hf h, cGtDetIdentity, consDetIdentity,
    fun B B' => hWHB, fun φ hφ => ⟨continuousOnInProof_3 sh hU hφ, totalDegreeGt_3 fl hU hφ⟩⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
