import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.TaylorEmbeddings.FgTopIffAlgebraicClosure

set_option autoImplicit false
namespace UniformBounds.algebraMapInProof_160
open IntermediateField

theorem uniformBounds_65 : UniformBounds.SubmoduleConditionCondition_30 := by
  classical
  intro vEqZero sub down wp ad k Ω R _ _ _ _ _ _ _ _
  have h : IntermediateFieldCharZeroFgTopIff fun k K _ _ _ => GT.GeneralType k K := ⟨fun _ _ _ _ _ a => a.1, sub, down⟩
  refine haveIFinite h (fun F _ _ fg => ?_) k Ω R
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) F).injective
  refine matrixMembership_3 h F fun Ω R _ _ _ _ _ _ aMemIntermediateField a b => ?_
  obtain ⟨permInProof_13, n, t, -, -, -, tb, -⟩ := id a
  obtain ⟨submoduleZMod_10, n', y, D, -, -, isTranscendenceBasisInProof_33, du, -⟩ := id b
  exact ad F (wp F fg) Ω R (Fin n) (Fin n') t y D permInProof_13 tb
    ⟨submoduleZMod_10, isTranscendenceBasisInProof_33, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ aMemIntermediateField b a

end UniformBounds.algebraMapInProof_160
