import P.FunctionFieldValuations.ProperModelCharts.AwayHomogeneousSubmodule
import P.FunctionFieldValuations.ProperModelCharts.InjectiveEqIsPushout

namespace Arithmetic.FunctionFieldValuations
open StalkSpecializesFromSpecStalkTheory

set_option linter.unusedVariables false in
theorem existsDimDegBound (h : ContractDataAtlasLocContractData) : CharZeroOpensCondition := by
  intro F _ _
  refine ⟨fun ι _ ρ hρ => ?_, fun M => ⟨fun U A hU h hA h0 => existsSubringClosure M hU hA h0, fun F' _ i M' h => ?_⟩⟩
  · obtain ⟨M, U, hU⟩ := existsDim ρ hρ
    refine ⟨M, U, hU, fun y => ?_⟩
    obtain ⟨W, hW⟩ := degBoundInProof_8 M y
    exact ⟨W, hW.1, fun j hj hA => hW.zModIff (hU j hj) hA⟩
  · obtain ⟨π, hπ, e⟩ := injectiveEqIsPushout M i M' h
    exact ⟨π, hπ, fun y => (presheafIffSpec M i M' π y).2 e⟩

end Arithmetic.FunctionFieldValuations
