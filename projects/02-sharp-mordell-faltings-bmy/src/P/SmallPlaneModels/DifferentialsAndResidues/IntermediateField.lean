module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValueEqZero
public import P.SmallPlaneModels.DifferentialsAndResidues.FilterAtTop
public import P.SmallPlaneModels.DifferentialsAndResidues.ExistsValuationSubringFinrankBound

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
def intermediateFieldInProof_15 (x : F) : EncPrimrecCondition k k⟮x⟯ k F := EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)

variable {x : F} (hx : CoeffSubfieldCondition k x)
include hx

theorem submoduleRestrictScalars : submoduleInProof_4 k k⟮x⟯ := by
  refine submoduleInProof_4.intermediateFieldGt _ fun e => hx.1 ?_
  have hmem : x ∈ (⊥ : IntermediateField k F) := e ▸ IntermediateField.mem_adjoin_simple_self k x
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ha ▸ isAlgebraic_algebraMap a

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem intermediateFieldAdjoinSimple : CoeffSubfieldCondition k (IntermediateField.AdjoinSimple.gen k x) := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).1 ?_, ⟨fun y => ?_⟩⟩
  · rw [AdjoinSimple.algebraMap_gen]
    exact hx.1
  · have hy : y ∈ k⟮AdjoinSimple.gen k x⟯ := by
      have hmapImpl : ((k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯)) = k⟮x⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val,
          AdjoinSimple.coe_gen]
      have : (y : F) ∈ (k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯) := by
        rw [hmapImpl]
        exact y.2
      obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 this
      exact (Subtype.ext hzy : z = y) ▸ hz
    exact isSeparable_algebraMap (F := k⟮AdjoinSimple.gen k x⟯) ⟨y, hy⟩

end FunctionFieldDifferentials
