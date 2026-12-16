module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OrderDualCondition

@[expose] public section

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory

open IsCompleteCAT0

variable {X : Type} [MulAction mixedRenamingGroup X]

def renamingDisjoint (X : Type) [MulAction mixedRenamingGroup X] (Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop) (J : Finset MixedAlphabetIndex) : Set X :=
  {y | ∀ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem monotoneRenamingDisjoint (Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop) : Monotone (renamingDisjoint X Q) :=
  fun _ _ hle _ hy g I' hq hg hoff => hy g I' hq hg (Finset.disjoint_of_subset_right hle hoff)

def IRenamingCondition (Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop) (A : Finset MixedAlphabetIndex) : Prop :=
  ∀ (σ g : mixedRenamingGroup) (S I' I'' : Finset MixedAlphabetIndex), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem mulSmulMulInvCancelLeftEq {σ g : mixedRenamingGroup} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [smul_smul, show g * σ = σ * (σ⁻¹ * g * σ) by group, mul_smul, h]

theorem renamingDisjointMembership {Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop} {A J J' : Finset MixedAlphabetIndex} (hQ : IRenamingCondition Q A)
    {σ : mixedRenamingGroup} (hσ : EquivPermCondition σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ renamingDisjoint X Q J) :
    σ • y ∈ renamingDisjoint X Q J' := by
  intro g I' hq hg hoff
  obtain ⟨I'', hLhs, hJImpl, hAI⟩ := existsIRenaming hσ hg
  exact mulSmulMulInvCancelLeftEq (hy _ I''
    (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hB => hAI B (hA.mono_left hB)) hq) hLhs (hJImpl hoff))

variable [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul mixedRenamingGroup X]

theorem renamingDisjoint_2 {o : X} (ho : ∀ g : mixedRenamingGroup, g • o = o) (Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop)
    (J : Finset MixedAlphabetIndex) : IsClosedConvexNonempty (renamingDisjoint X Q J) := by
  have hsetImpl : renamingDisjoint X Q J = ⋂ (g) (I') (_ : Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J),
      {y : X | g • y = y} := by
    ext; simp [renamingDisjoint]
  rw [hsetImpl]
  exact ⟨isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id,
    IsGeodesicallyConvex.memIInter fun g => IsGeodesicallyConvex.memIInter fun _ => IsGeodesicallyConvex.memIInter fun _ =>
      memSetOfEqMetricSpaceEq (isometry_smul X g) isometry_id, ⟨o, by simp [ho]⟩⟩

theorem projIdentity_10 {o : X} (ho : ∀ g : mixedRenamingGroup, g • o = o) {Q : mixedRenamingGroup → Finset MixedAlphabetIndex → Prop}
    {A : Finset MixedAlphabetIndex} (hQ : IRenamingCondition Q A) {u : X}
    (hu : ∀ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset MixedAlphabetIndex} (hJImpl : Disjoint J A) : proj (renamingDisjoint X Q J) u = proj (renamingDisjoint X Q ∅) u := by
  have cc := renamingDisjoint_2 ho Q
  set D : Set X := ⋃ K : Finset MixedAlphabetIndex, renamingDisjoint X Q (K \ A)
  have hD := (closureGtProj (fun K => cc (K \ A))
    (fun _ _ h => monotoneRenamingDisjoint Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have hsub : ∀ K, Disjoint K A → renamingDisjoint X Q K ⊆ D := fun K hK y hy =>
    Set.mem_iUnion.2 ⟨K, by rwa [Finset.sdiff_eq_self_of_disjoint hK]⟩
  have hinImpl : proj (closure D) u ∈ renamingDisjoint X Q ∅ := by
    intro g I' hq hg _
    refine projMemL hD (isClosed_eq (isometry_smul X g).continuous continuous_id) u ?_
    rintro y ⟨_, ⟨K, rfl⟩, hy⟩
    obtain ⟨σ, K', hK', hσ⟩ := existsDisjoint (K \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at hK'
    have hA : Disjoint A (K \ A ∪ K') :=
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hK'.2.1.symm⟩
    have hmem := renamingDisjointMembership hQ hσ hA hy
    refine ⟨σ • y, hsub K' hK'.2.1 hmem, hmem g I' hq hg hK'.2.2.symm, ?_⟩
    conv_lhs => rw [← hu σ _ hσ.renaming.1 hA, dist_smul]
  have key : ∀ K, Disjoint K A → proj (renamingDisjoint X Q K) u = proj (closure D) u := fun K hK =>
    projIdentity_4 (cc K) hD ((hsub K hK).trans subset_closure)
      (monotoneRenamingDisjoint Q (Finset.empty_subset K) hinImpl)
  rw [key J hJImpl, key ∅ (Finset.disjoint_empty_left A)]

end ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
