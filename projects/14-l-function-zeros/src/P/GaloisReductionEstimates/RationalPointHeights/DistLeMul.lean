module
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj
public import P.GaloisReductionEstimates.RationalPointHeights.Top

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FamilyOperations
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

section IntermediateFieldAlgebraicCondition_2

variable {X : Type} [MetricSpace X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X]
  {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem distLeMul_105 {I J : Finset MixedAlphabetIndex} (hIJ : Disjoint I J) {T : MixedSampleSpace → Γ}
    (hT : (FamElimInrDepNilData.cardLeMul I).Is T) {A : MixedSampleSpace → G} (hA : IsUniformLocal A) (dependsOnInProof_17 : DependsOn A (J : Set MixedAlphabetIndex))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : mixedRenamingGroup} (renamingInProof_10 : Renaming ς.1 (I ∪ J)) (hLocEqT : moveVar ς T = T)
    (hLocEqAdd_2 : moveVar ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : RenamingDisjointCondition I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : mixedRenamingGroup} (hg : moveVar g T = T) : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨I₁, hHdIdentity_3, hg₁⟩ := RenamingPermTheory.existsDisjoint_3 hT hg
  obtain ⟨e, I₂, hd, he⟩ := existsDisjoint I₁ (I ∪ J)
  have hI₂ : Disjoint I₂ (I ∪ I₁) := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd hx (by simp only [Finset.mem_union] at h ⊢; tauto)
  have hDisjointEqDisjointLeft : Disjoint I I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have hDisjointEqDisjointLeft_5 : Disjoint J I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have heR := he.renaming
  have heuImpl : e • u = u := hu e (I₁ ∪ I₂) heR.1 (Finset.disjoint_union_right.2 ⟨hHdIdentity_3, hDisjointEqDisjointLeft⟩)
  have key := RenamingPermTheory.distLeMul_70 hIJ hDisjointEqDisjointLeft hDisjointEqDisjointLeft_5 hT dependsOnInProof_17 hι renamingInProof_10 hLocEqAdd_2 hu hδ (hg₁.conj hHdIdentity_3 he hI₂)
  have e1 : dist ((e * g * e) • u) u = dist (g • u) u := by
    rw [mul_smul, mul_smul, heuImpl]
    have h := dist_smul e (g • u) u
    rwa [heuImpl] at h
  rw [← e1]
  exact key

theorem submoduleMatrix_160 {I J : Finset MixedAlphabetIndex} (hIJ : Disjoint I J) {T : MixedSampleSpace → Γ}
    (hT : (FamElimInrDepNilData.cardLeMul I).Is T) {A : MixedSampleSpace → G} (hA : IsUniformLocal A) (dependsOnInProof_17 : DependsOn A (J : Set MixedAlphabetIndex))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : mixedRenamingGroup} (renamingInProof_10 : Renaming ς.1 (I ∪ J)) (hLocEqT : moveVar ς T = T)
    (hLocEqAdd_2 : moveVar ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : RenamingDisjointCondition I u) (h : ς • u = u) : IsFixedByStabilizer T u := by
  intro g hg
  have h0 := distLeMul_105 hIJ hT hA dependsOnInProof_17 hι renamingInProof_10 hLocEqT hLocEqAdd_2 hu (δ := 0) (by simp [h]) hg
  exact dist_le_zero.mp (by simpa using h0)

end IntermediateFieldAlgebraicCondition_2

section CondSuccCondition

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X]
  [SMulCommClass mixedRenamingGroup ℝ≥0 X] {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem distLeMul_66 {I J : Finset MixedAlphabetIndex} (hIJ : Disjoint I J) {T : MixedSampleSpace → Γ}
    (hT : (FamElimInrDepNilData.cardLeMul I).Is T) {A : MixedSampleSpace → G} (hA : IsUniformLocal A) (dependsOnInProof_17 : DependsOn A (J : Set MixedAlphabetIndex))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : mixedRenamingGroup} (renamingInProof_10 : Renaming ς.1 (I ∪ J)) (hLocEqT : moveVar ς T = T)
    (hLocEqAdd_2 : moveVar ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : RenamingDisjointCondition I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ) :
    dist u (projFixedByStabilizer T u) ≤ 4 * δ := by
  let S : Subgroup mixedRenamingGroup :=
    { carrier := {g | moveVar g T = T}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        funext ω
        exact (congrFun hb (a.1.symm ω)).trans (congrFun ha ω)
      one_mem' := by
        simp only [Set.mem_setOf_eq]
        funext ω
        rfl
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        funext ω
        have h := congrFun ha (a.1 ω)
        simp only [moveVar, Function.comp_apply, Equiv.symm_apply_apply] at h
        exact h.symm }
  haveI : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : mixedRenamingGroup)⟩
  obtain ⟨p, hp, hpu⟩ := IsCompleteCAT0.distLeR (G := S) u (4 * δ) fun g =>
    distLeMul_105 hIJ hT hA dependsOnInProof_17 hι renamingInProof_10 hLocEqT hLocEqAdd_2 hu hδ g.2
  have mulRingNorm : p ∈ {y : X | IsFixedByStabilizer T y} := fun g hg => hp ⟨g, hg⟩
  have hc := submoduleMatrixIsClosed (X := X) T
  calc dist u (projFixedByStabilizer T u) ≤ dist u p := IsCompleteCAT0.distBound_14 (hc.1.projIdentitySmul hc.2) u mulRingNorm
    _ = dist p u := dist_comm _ _
    _ ≤ 4 * δ := hpu

end CondSuccCondition

end ArtinLSeries.FamilyOperations
