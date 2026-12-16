module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.DisjointBiUnionLeftDisjointBiUnionTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

theorem locInProof_40 {ν : Type} {G : ν → Type} {X : ∀ γ, MixedSampleSpace → G γ} (hX : Loc fun o γ => X γ o)
    {Γ : Type} {Z : MixedSampleSpace → Γ} (S : Finset ν) (hZImpl : IsDeterminedBy Z (fun o (γ : S) => X γ o)) : Loc Z := by
  obtain ⟨J, hJImpl⟩ := hX
  exact ⟨J, fun ω ω' h => hZImpl ω ω' (funext fun γ => congrFun (hJImpl h) γ.1)⟩

theorem dependsOnLoc_2 [DecidableEq MixedAlphabetIndex] {ν : Type} {G : ν → Type} {X : ∀ γ, MixedSampleSpace → G γ} (g : mixedRenamingGroup)
    (I : ν → Finset MixedAlphabetIndex) (hI : ∀ γ, DependsOn (moveVar g (X γ)) (I γ : Set MixedAlphabetIndex)) {Γ : Type} {Z : MixedSampleSpace → Γ}
    (S : Finset ν) (hZImpl : IsDeterminedBy Z (fun o (γ : S) => X γ o)) :
    DependsOn (moveVar g Z) ((S.biUnion I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  intro ω ω' h
  apply hZImpl
  funext γ
  apply hI γ.1
  intro n hn
  exact h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ.1, γ.2, hn⟩))

theorem disjointBiUnion_2 [DecidableEq MixedAlphabetIndex] {ν : Type} {I : ν → Finset MixedAlphabetIndex}
    (hIp : Pairwise fun a b => Disjoint (I a) (I b)) {S S' : Finset ν} (hS : Disjoint S S') :
    Disjoint (S.biUnion I) (S'.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]
  intro γ hγ
  rw [Finset.disjoint_biUnion_right]
  intro δ hδ
  exact hIp fun e => Finset.disjoint_left.mp hS hγ (e ▸ hδ)

theorem locLoc_3 {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, MixedSampleSpace → G γ} (hX : IsUniformLocal fun o γ => X γ o) {κ : Type} [Fintype κ] {Γ : κ → Type}
    (Z : ∀ α, MixedSampleSpace → Γ α) (S : κ → Finset ν) (hS : Pairwise fun α β => Disjoint (S α) (S β))
    (hZImpl : ∀ α, IsDeterminedBy (Z α) (fun o (γ : S α) => X γ o)) : MutuallyIndependent Z := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (iffCardSubmoduleIndep.mp hX).2.pairwiseGtDisjoint
  have hloc : ∀ α, Loc (Z α) := fun α => locInProof_40 hX.1 (S α) (hZImpl α)
  have hg : MutuallyIndependent fun α => moveVar g (Z α) :=
    ExportDependsOnTheory.keyInductionOn (I := fun α => (S α).biUnion I)
      (fun α => dependsOnLoc_2 g I hI (S α) (hZImpl α))
      (fun a b hab => disjointBiUnion_2 hIp (hS hab))
  have ht : Loc (fun o α => Z α o) := by
    obtain ⟨J, hJImpl⟩ := hX.1
    exact ⟨J, fun ω ω' h => funext fun α => hZImpl α _ _ (funext fun γ => congrFun (hJImpl h) γ.1)⟩
  refine ⟨hloc, fun c => ?_⟩
  have e1 := ExportDependsOnTheory.locInProof_6 ht g c
  have h1 : (fun ω => ∀ α, Z α ω = c α) = fun ω => (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  have h2 : (fun ω => ∀ α, moveVar g (Z α) ω = c α) = fun ω => moveVar g (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  rw [h1, ← e1, ← h2, hg.2 c]
  exact Finset.prod_congr rfl fun α _ => ExportDependsOnTheory.locInProof_6 (hloc α) g (c α)

theorem indepInProof_17 {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, MixedSampleSpace → G γ} (hX : IsUniformLocal fun o γ => X γ o) {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    {S S' : Finset ν} (hS : Disjoint S S') (hZImpl : IsDeterminedBy Z (fun o (γ : S) => X γ o))
    (hZ' : IsDeterminedBy Z' (fun o (γ : S') => X γ o)) : Indep Z Z' := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (iffCardSubmoduleIndep.mp hX).2.pairwiseGtDisjoint
  have h := (indepInProof (dependsOnLoc_2 g I hI S hZImpl) (dependsOnLoc_2 g I hI S' hZ')
    (disjointBiUnion_2 hIp hS)).locInProof g⁻¹
  have hinv : ∀ {T : Type} (Y : MixedSampleSpace → T), moveVar g⁻¹ (moveVar g Y) = Y := fun Y => by
    funext ω
    show Y (g.1.symm ((g⁻¹).1.symm ω)) = Y ω
    congr 1
    simp [Equiv.Perm.inv_def]
  rwa [hinv, hinv] at h

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.DisjointBiUnionLeftDisjointBiUnionTheory
