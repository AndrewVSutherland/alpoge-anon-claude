module
public import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubPurePureData
public import P.Framework.GaussianModels.StepRankIntegrals.SMembership
import P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework

theorem L2Filtration.addIdentity_607 {L : Type*} [CompleteRankLattice L] (y y' : L2Filtration L) :
    (y ⊔ y').firstMoment + (y ⊓ y').firstMoment = y.firstMoment + y'.firstMoment := by
  simp only [L2Filtration.stepIdentity_7, ← integral_add (L2Filtration.integrableGtStep_5 _) (L2Filtration.integrableGtStep_5 _)]
  congr 1; funext a; have := RealValuedLattice.val_sup_add_val_inf (y.step a) (y'.step a); simp only [L2Filtration.stepIdentity_23, L2Filtration.stepIdentity_11]; linarith

theorem L2Filtration.stepIdentityEq_4 {L : Type*} [CompleteRankLattice L] (y y' : L2Filtration L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [L2Filtration.stepIdentity_11, L2Filtration.stepIdentity_23, L2Filtration.stepEqBot]; split_ifs <;> simp

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem SubSubConditionCondition.isomorphicImpl {s : Set (T.Sub ι)} (h : T.SubSubConditionCondition s S) (h' : T.SubSubConditionCondition s S') : S = S' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

private theorem addIdentity_78 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toLatticeSystem.logIndex (S ⊔ S') + T.toLatticeSystem.logIndex (S ⊓ S') = T.toLatticeSystem.logIndex S + T.toLatticeSystem.logIndex S' :=
  T.toLatticeSystem.addIdentity_78 ⟨S, hS⟩ ⟨S', hS'⟩

private theorem monotoneHBGt (t : ℝ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.SubSubConditionCondition s S) :
    T.SubSubConditionCondition ((fun A => T.scale t A) '' s) (T.scale t S) := by
  refine ⟨T.scale_mem_C t S h.1, ?_, fun B hB ub => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (monotoneInProof t (hs A hA) h.1).2 (h.2.1 A hA)
  · have hB' := T.scale_mem_C (-t) B hB
    have e : T.scale t (T.scale (-t) B) = B := by rw [← singleEqMul _ _ hB, add_neg_cancel, sIdentity hB]
    rw [← e, monotoneInProof t h.1 hB']
    exact h.2.2 _ hB' fun A hA => (monotoneInProof t (hs A hA) hB').1 (by rw [e]; exact ub _ ⟨A, hA, rfl⟩)

private theorem nIdentityIntegralIdentityMem : T.o ∈ T.C Unit := by simpa only [nIdentity] using (hSSIdentityMem : T.o.pow Unit ∈ T.C Unit)
private theorem submoduleSystemSubMem_2 : T.o ∈ T.L Unit := by simpa only [nIdentity] using T.pow_mem Unit
private theorem integralIdentityEqZero : T.toLatticeSystem.logIndex T.o = 0 := by simpa only [nIdentity] using T.toLatticeSystem.integralIdentityEqZero Unit

end ClosedSubmoduleSystem

namespace ClosedSubPurePureData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T)

private theorem mvPolynomialNeIsHomogeneous (S : M.Sub Unit) : b.grpOver S ∈ T.C Unit := (b.pure S).1.1
private theorem subIdentityMonoLe (S : M.Sub Unit) : b.grpOver S ≤ T.o := (b.pure S).1.2.1.trans_eq (ClosedSubmoduleSystem.nIdentity _)

def RangeStepCondition_3 (y : M.F) (n : T.Sub Unit) : Prop := T.SubSubConditionCondition (Set.range fun β => T.scale (-β) (b.grpOver (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem RangeStepCondition_3.le (h : b.RangeStepCondition_3 y n) (β : ℝ) : T.scale (-β) (b.grpOver (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem RangeStepCondition_3.stepLeN (h : b.RangeStepCondition_3 y n) : b.grpOver (y.step 0) ≤ n := by
  have := h.le 0; rwa [neg_zero, ClosedSubmoduleSystem.sIdentity (b.mvPolynomialNeIsHomogeneous _)] at this

theorem RangeStepCondition_3.mono (h : b.RangeStepCondition_3 y n) (h' : b.RangeStepCondition_3 y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((ClosedSubmoduleSystem.monotoneInProof _ (b.mvPolynomialNeIsHomogeneous _) (b.mvPolynomialNeIsHomogeneous _)).2 (b.grpOver.mono (le β))).trans (h'.le β)

theorem RangeStepCondition_3.natAbsInProof (h : b.RangeStepCondition_3 y n) (c : ℝ) : b.RangeStepCondition_3 (y.shift c) (T.scale (-c) n) := by
  unfold RangeStepCondition_3
  convert ClosedSubmoduleSystem.monotoneHBGt (-c) (by rintro _ ⟨β, rfl⟩; exact T.scale_mem_C _ _ (b.mvPolynomialNeIsHomogeneous _)) h using 1
  rw [← Set.range_comp, ← (Equiv.addRight c).surjective.range_comp]
  congr 1; funext β
  show T.scale (-(β + c)) (b.grpOver (y.step (β + c - c))) = T.scale (-c) (T.scale (-β) (b.grpOver (y.step β)))
  rw [add_sub_cancel_right, ← ClosedSubmoduleSystem.singleEqMul _ _ (b.mvPolynomialNeIsHomogeneous _), neg_add_rev]

variable (hm : M.mass = 1)
include hm

variable (b) in
theorem existsMassSub (y : M.F) : ∃ n ∈ T.L Unit, b.RangeStepCondition_3 y n ∧ T.toLatticeSystem.logIndex n = y.firstMoment := by
  have f : (fun β => T.localRank (b.grpOver (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then ArithmeticProofFramework.totalRank (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.matrixEqRange, hm, Fintype.card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, hvImpl⟩ := ClosedSubmoduleSystem.rangeEqCard (fun β => (b.pure (y.step β)).1)
    (fun β β' h => b.grpOver.mono (y.anti h)) (by rw [f]; exact y.integrableGtStep_5)
  exact ⟨n, hn, hj, by rw [hvImpl, f, ← L2Filtration.stepIdentity_7]⟩

theorem stepInProof_7 : b.RangeStepCondition_3 0 T.o := by
  obtain ⟨n, hn, hj, hvImpl⟩ := existsMassSub b hm 0
  have := hj.stepLeN
  simp [L2Filtration.stepEqBot, b.subIdentity_2 hm, ClosedSubmoduleSystem.nIdentity] at this
  rwa [ClosedSubmoduleSystem.sIdentity_17 ClosedSubmoduleSystem.submoduleSystemSubMem_2 hn this (by rw [hvImpl, L2Filtration.valueEqZero_6, ClosedSubmoduleSystem.integralIdentityEqZero])]

theorem RangeStepCondition_3.zModIff (h : b.RangeStepCondition_3 y n) : n ∈ T.L Unit := by
  obtain ⟨n', hn', h', -⟩ := existsMassSub b hm y; rwa [ClosedSubmoduleSystem.SubSubConditionCondition.isomorphicImpl h h']

theorem RangeStepCondition_3.integralIdentity (h : b.RangeStepCondition_3 y n) : T.toLatticeSystem.logIndex n = y.firstMoment := by
  obtain ⟨n', -, h', hvImpl⟩ := existsMassSub b hm y; rwa [ClosedSubmoduleSystem.SubSubConditionCondition.isomorphicImpl h h']

theorem RangeStepCondition_3.stepLeAntisymm (h : b.RangeStepCondition_3 y n) : b.RangeStepCondition_3 (y ⊔ 0) (n ⊔ T.o) := by
  have term : ∀ β, T.scale (-β) (b.grpOver ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.scale (-β) T.o else T.scale (-β) (b.grpOver (y.step β)) := fun β => by
    rw [L2Filtration.stepIdentity_23, L2Filtration.stepEqBot]; split_ifs <;> simp [b.subIdentity_2 hm, ClosedSubmoduleSystem.nIdentity]
  refine ⟨(T.C Unit).sup_mem h.1 ClosedSubmoduleSystem.nIdentityIntegralIdentityMem, ?_, fun B hB ub => sup_le (h.2.2 B hB ?_) ?_⟩
  · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
    exacts [(T.scale_le _ (by linarith) _ ClosedSubmoduleSystem.nIdentityIntegralIdentityMem).trans le_sup_right, (h.le β).trans le_sup_left]
  · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
    exacts [((ClosedSubmoduleSystem.monotoneInProof _ (b.mvPolynomialNeIsHomogeneous _) ClosedSubmoduleSystem.nIdentityIntegralIdentityMem).2 (b.subIdentityMonoLe _)).trans this, this]
  · simpa [ClosedSubmoduleSystem.sIdentity ClosedSubmoduleSystem.nIdentityIntegralIdentityMem] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)

theorem RangeStepCondition_3.integralIdentityIdentity_30 (h : b.RangeStepCondition_3 y n) : T.toLatticeSystem.logIndex (n ⊓ T.o) = (y ⊓ 0).firstMoment := by
  have e := ClosedSubmoduleSystem.addIdentity_78 (h.zModIff hm) ClosedSubmoduleSystem.submoduleSystemSubMem_2
  have := L2Filtration.addIdentity_607 y 0
  rw [(h.stepLeAntisymm hm).integralIdentity hm, h.integralIdentity hm, ClosedSubmoduleSystem.integralIdentityEqZero] at e; rw [L2Filtration.valueEqZero_6] at this; linarith

theorem RangeStepCondition_3.degreeOfLeN (h : b.RangeStepCondition_3 y n) (h' : b.RangeStepCondition_3 y' n') (e : (y ⊔ y').firstMoment ≤ T.toLatticeSystem.logIndex (n ⊔ n')) :
    b.RangeStepCondition_3 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, hLogLeL, hj, hvImpl⟩ := existsMassSub b hm (y ⊓ y')
  have mod := ClosedSubmoduleSystem.addIdentity_78 (h.zModIff hm) (h'.zModIff hm)
  have := L2Filtration.addIdentity_607 y y'
  rw [h.integralIdentity hm, h'.integralIdentity hm] at mod
  rwa [← ClosedSubmoduleSystem.sIdentity_17 hLogLeL ((T.L Unit).inf_mem (h.zModIff hm) (h'.zModIff hm))
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [hvImpl]; linarith)]

theorem RangeStepCondition_3.stepBoundInProof_15 (h : b.RangeStepCondition_3 y n) (h' : b.RangeStepCondition_3 y' n')
    (e : (y ⊔ y').firstMoment ≤ T.toLatticeSystem.logIndex (n ⊔ n')) : b.grpOver (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := existsMassSub b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx ClosedSubmoduleSystem.submoduleSystemSubMem_2
  have m1 := ClosedSubmoduleSystem.addIdentity_78 (ho (h.zModIff hm)) (ho (h'.zModIff hm))
  rw [inf_inf_inf_comm, inf_idem, (h.degreeOfLeN hm h' e).integralIdentityIdentity_30 hm, h.integralIdentityIdentity_30 hm, h'.integralIdentityIdentity_30 hm] at m1
  have prodEqMul := L2Filtration.addIdentity_607 (y ⊓ 0) (y' ⊓ 0)
  rw [← L2Filtration.stepIdentityEq_4, inf_inf_inf_comm, inf_idem] at prodEqMul
  rw [ClosedSubmoduleSystem.sIdentity_17 ((T.L Unit).sup_mem (ho (h.zModIff hm)) (ho (h'.zModIff hm))) (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.integralIdentityIdentity_30 hm]; linarith), ← L2Filtration.stepIdentity_23]
  exact le_inf hj.stepLeN (b.subIdentityMonoLe _)
end ClosedSubPurePureData

end ArithmeticProofFramework
