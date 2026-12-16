module
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}
theorem memMapInvFunEq (h : ∀ v ∈ C, z v = z' v) : fibZMod p C z s = fibZMod p C z' s :=
  rangeConditionOnePointEq p _ _ _ _ (Finset.forall_mem_map.2 fun v hvImpl => by simp only [invFunEqU, h v hvImpl])
theorem sumBound_10 (u : M.F) : ∑ v ∈ C, conePairing u (z v) ≤ conePairing u (fibZMod p C z s) := by
  simpa [matrixIdentity u, invFunEqU, fibZMod] using
    matrixBound_6 p (C.map (onePointEmbedding p)) (fun w => z (Function.invFun (onePointEmbedding p) w)) (onePointEmbedding p s) u
private theorem sumIdentity_821 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v))
    (b : OnePoint (ZMod p) → ℝ≥0) : RadialMetricAction.IdealIndRenameBindData n n' (fibZMod p C z s) ∧
      fibZMod p C (fun v => z v ⊞₂ b v • n) s = fibZMod p C z s ⊞₂ (∑ v ∈ C, b v) • n := by
  have hk' : ∀ w ∈ C.map (onePointEmbedding p), L2Filtration.PairingsCancelOnSteps n n' (z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w)) :=
    Finset.forall_mem_map.2 fun v hvImpl => by rw [invFunEqU]; exact hn.iffStepAddComm.2 (hk v hvImpl)
  have e := sumIdentity_6 p _ _ (onePointEmbedding p s) hn hk' fun w => b (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w)
  simp only [Finset.sum_map, invFunEqU] at e
  exact ⟨hn.iffStepAddComm.1 (onePointLab p _ _ _ hn hk'), e⟩
open Classical in
theorem cardIdentity_13 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v)) :
    RadialMetricAction.IdealIndRenameBindData n n' (fibZMod p C z s) ∧
      ∀ a ∈ C, fibZMod p C (fun v => if v = a then z v ⊞₂ n else z v) s = fibZMod p C z s ⊞₂ n := by
  refine ⟨(sumIdentity_821 hn hk 0).1, fun a ha => ?_⟩
  have e := (sumIdentity_821 (s := s) hn hk fun v => if v = a then 1 else 0).2
  rw [Finset.sum_ite_eq', ite_eq_left ha, one_smul] at e; rw [← e]
  exact memMapInvFunEq fun v _ => by split_ifs <;> simp [boxEqTop]
theorem cardIdentity_18 {P : Set M.F} (hP : SmulBoxSpanDisjointUnionRightData P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, CharZeroCondition_2 P (x v) (φ v))
    {y : M.F} (hy : CharZeroCondition_2 P y fun u => ∑ v ∈ C, φ v u) :
    fibZMod p C (fun v => z v ⊞₂ x v) s = fibZMod p C z s ⊞₂ y := by
  classical
  have key : ∀ T ⊆ C, ∃ w, CharZeroCondition_2 P w (fun u => ∑ v ∈ T, φ v u) ∧
      fibZMod p C (fun v => if v ∈ T then z v ⊞₂ x v else z v) s = fibZMod p C z s ⊞₂ w := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, (CharZeroCondition_2.aevalIff hP).congr fun u _ => by simp, by simp [boxEqTop]⟩
    | insert a T ha ih =>
      intro hT; obtain ⟨w, hw, e⟩ := ih ((Finset.subset_insert a T).trans hT)
      obtain ⟨hForallMemMap, o, k⟩ := (hx a).lamEqFinrankIdentity
      have st := (cardIdentity_13 (s := s) (z := fun v => if v ∈ T then z v ⊞₂ x v else z v) o
        fun v hvImpl => k _ (by split_ifs; exacts [hP.box _ (hz v hvImpl) _ (hx v).mem, hz v hvImpl])).2 a
        (hT (Finset.mem_insert_self a T))
      rw [e, IdealIndRenameBindData.elimInProof o (cardIdentity_13 o fun v hvImpl => k _ (hz v hvImpl)).1 (k _ hw.mem), ← memMapInvFunEq] at st
      · exact ⟨w ⊞₂ x a, (hw.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm],
          st⟩
      · intro v _; by_cases hva : v = a <;> simp [hva, ha]
  obtain ⟨w, hw, e⟩ := key C subset_rfl
  rw [← CharZeroCondition_2.isomorphicImpl hw hy fun _ _ => rfl, ← e]; exact memMapInvFunEq fun v hvImpl => by rw [ite_eq_left hvImpl]
end ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
