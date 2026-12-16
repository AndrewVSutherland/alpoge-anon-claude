import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.AlternantForms.SubmatrixHF

set_option autoImplicit false
namespace ProjectiveVarieties.E
theorem computableFactorialPosMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsAlgClosedMatrixCondition → DetCondition_7 := by
  intro o e hj
  have c := fun {f g : ℕ → ℕ} => (e.searchInProof f g).2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have q := (c i i).2.1
  refine ⟨_, (c (c (c i (c i q).2.1).1 (c (c i i).2.2.2 (c q i).2.2.1).2.1).1 i).2.2.2, fun σ => ⟨Nat.factorial_pos _, fun s N n d a b k _ F l h ha hd =>
    IndepMatrixCondition.sMemEval o.toInrGtFlowData o.globalInProof_2 o.globalInProof_7 hj F (fun m p u z => h ?_) ha hd⟩⟩
  obtain ⟨t, ht⟩ := Nat.dvd_factorial p (u.trans (IndepMatrixCondition.ackBound l hd))
  exact (congrArg Nat.cast ht).trans (by rw [Nat.cast_mul, z, zero_mul])
end ProjectiveVarieties.E
