module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisReductionEstimates.UniformModularVariables.RecGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

namespace Iid

theorem existsDependsOnLoc {D Γ : Type} [DecidableEq D] {V : MixedSampleSpace → Γ} (hV : Loc V) (J : Finset MixedAlphabetIndex)
    (s : Finset D) : ∃ (h : D → mixedRenamingGroup) (I : D → Finset MixedAlphabetIndex), (∀ j ∈ s, DependsOn (moveVar (h j) V) (I j : Set MixedAlphabetIndex)) ∧
      (∀ j ∈ s, Disjoint J (I j)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, I, h1, h2, h3⟩ := ih
    obtain ⟨g, I', hd, hg⟩ := existsDisjointDependsOn hV (J ∪ s.biUnion I)
    have hJImpl : Disjoint J I' := (Finset.disjoint_union_left.1 hd).1
    have hs : ∀ j ∈ s, Disjoint (I j) I' := (Finset.disjoint_biUnion_left _ _ _).1 (Finset.disjoint_union_left.1 hd).2
    have hNeInProof : ∀ j ∈ s, j ≠ a := fun j hj e => ha (e ▸ hj)
    refine ⟨Function.update h a g, Function.update I a I', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hg
      · simp only [Function.update_of_ne (hNeInProof j hj)]
        exact h1 j hj
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hJImpl
      · simp only [Function.update_of_ne (hNeInProof j hj)]
        exact h2 j hj
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with hia | his
      · subst hia
        rcases Finset.mem_insert.1 hj with hjaImpl | hjs
        · exact absurd hjaImpl.symm hij
        · simp only [Function.update_self, Function.update_of_ne (hNeInProof j hjs)]
          exact (hs j hjs).symm
      · rcases Finset.mem_insert.1 hj with hjaImpl | hjs
        · subst hjaImpl
          simp only [Function.update_self, Function.update_of_ne (hNeInProof i his)]
          exact hs i his
        · simp only [Function.update_of_ne (hNeInProof i his), Function.update_of_ne (hNeInProof j hjs)]
          exact h3 i his j hjs hij

theorem dependsOnGtUniv {D : Type} [Fintype D] {Γ : D → Type} {Y : ∀ j, MixedSampleSpace → Γ j} {I : D → Finset MixedAlphabetIndex}
    (h : ∀ j, DependsOn (Y j) (I j : Set MixedAlphabetIndex)) :
    DependsOn (fun ω j => Y j ω) ((Finset.univ.biUnion I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  intro x y hxy
  funext j
  exact h j fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hn⟩))

theorem locGt_8 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z) (g : mixedRenamingGroup) :
    MutuallyIndependent fun α => moveVar g (Z α) := by
  refine ⟨fun α => (h.1 α).locInProof g, fun c => ?_⟩
  have hl : Loc fun ω => ∀ α, Z α ω = c α := (Loc.productSubmodules h.1).comp (fun z => ∀ α, z α = c α)
  rw [show (fun ω => ∀ α, moveVar g (Z α) ω = c α) = moveVar g (fun ω => ∀ α, Z α ω = c α) from rfl, locIdentity_2 g hl,
    h.2 c]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hl' : Loc fun ω => Z α ω = c α := (h.1 α).comp (fun z => z = c α)
  rw [show (fun ω => moveVar g (Z α) ω = c α) = moveVar g (fun ω => Z α ω = c α) from rfl, locIdentity_2 g hl']

end Iid

theorem indepGt_13 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {A : ∀ α, MixedSampleSpace → Γ α} {B : ∀ α, MixedSampleSpace → Δ α}
    (h : MutuallyIndependent fun α => pairVariables (A α) (B α)) (h' : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  classical
  haveI : ∀ α, Fintype (Set.range (pairVariables (A α) (B α))) := fun α => (h.1 α).finiteDimensionalFieldRange.fintype
  let T : ∀ α, MixedSampleSpace → Set.range (pairVariables (A α) (B α)) := fun α ω => ⟨pairVariables (A α) (B α) ω, ω, rfl⟩
  have hT : MutuallyIndependent T := by
    refine ⟨fun α => (h.1 α).rootSharpMordellConjecture fun ω ω' e => Subtype.ext e, fun c => ?_⟩
    have e1 : eventProbability (fun ω => ∀ α, T α ω = c α) = eventProbability (fun ω => ∀ α, pairVariables (A α) (B α) ω = (c α).1) :=
      propextSubmoduleEq fun ω => forall_congr' fun α => ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [e1, h.2 fun α => (c α).1]
    exact Finset.prod_congr rfl fun α _ => propextSubmoduleEq fun ω => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  exact ZeroFreeHalfPlane.indepGt_8 hT (A := A) (B := B) (fun α ω ω' e => congrArg Prod.fst (congrArg Subtype.val e))
    (fun α ω ω' e => congrArg Prod.snd (congrArg Subtype.val e)) h'

theorem locIdentity_15 {D Γ Δ Θ : Type} [Fintype D] [DecidableEq D] [Fintype Γ] {L : D → MixedSampleSpace → Γ}
    (hL : IsUniformLocal fun ω j => L j ω) {Z : MixedSampleSpace → Θ} (hi : Indep (fun ω j => L j ω) Z) {ℓ : MixedSampleSpace → Γ} (hℓ : IsUniformLocal ℓ)
    {W : MixedSampleSpace → Δ} (hW : Loc W) :
    ∃ g : D → mixedRenamingGroup, (∀ j, moveVar (g j) ℓ = L j) ∧ MutuallyIndependent (fun j => pairVariables (L j) (moveVar (g j) W)) ∧
      Indep (fun ω j => (L j ω, moveVar (g j) W ω)) Z := by
  obtain ⟨J0Impl, hJ0Impl⟩ := hi.2.1
  obtain ⟨h, I, h1, h2, h3⟩ := Iid.existsDependsOnLoc (hℓ.1.evalEqZero hW) J0Impl (Finset.univ : Finset D)
  let C : D → MixedSampleSpace → Γ × Δ := fun j => moveVar (h j) (pairVariables ℓ W)
  have hDependsOnEqMemUniv : ∀ j, DependsOn (C j) (I j : Set MixedAlphabetIndex) := fun j => h1 j (Finset.mem_univ _)
  have hAevalEqPow : Pairwise fun i j => Disjoint (I i) (I j) := fun i j hij =>
    h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hdis : Disjoint (Finset.univ.biUnion I) J0Impl :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => (h2 j (Finset.mem_univ _)).symm
  have hDependsOnIdentity_2 : ∀ j, DependsOn (moveVar (h j) ℓ) (I j : Set MixedAlphabetIndex) := fun j =>
    dependsOnInProof_3 (hDependsOnEqMemUniv j) fun ω ω' e => congrArg Prod.fst e
  have hTuImpl : IsUniformLocal fun ω j => moveVar (h j) ℓ ω :=
    iffCardSubmoduleIndep.2 ⟨fun j => hℓ.locInProof (h j), keyInductionOn hDependsOnIdentity_2 hAevalEqPow⟩
  have updateInProof_20 : Indep (fun ω j => moveVar (h j) ℓ ω) Z := indepInProof (Iid.dependsOnGtUniv hDependsOnIdentity_2) hJ0Impl hdis
  obtain ⟨k, hk1Impl, hk2Impl⟩ := residualByPowEqDecayLog (updateInProof_20.1.evalEqZero updateInProof_20.2.1) (hi.1.evalEqZero hi.2.1)
    (extIffHE updateInProof_20 hi (bothInProof hTuImpl hL) fun _ => rfl)
  have c1 : ∀ j, moveVar (k * h j) ℓ = L j := by
    intro j
    rw [locIdentity_4]
    funext ω
    exact congrFun (congrFun hk1Impl ω) j
  have c2 : ∀ j, pairVariables (L j) (moveVar (k * h j) W) = moveVar k (C j) := by
    intro j
    rw [← c1 j, locIdentity_4, locIdentity_4]
    rfl
  refine ⟨fun j => k * h j, c1, ?_, ?_⟩
  · rw [show (fun j => pairVariables (L j) (moveVar (k * h j) W)) = fun j => moveVar k (C j) from funext c2]
    exact Iid.locGt_8 (keyInductionOn hDependsOnEqMemUniv hAevalEqPow) k
  · have e : (fun ω j => (L j ω, moveVar (k * h j) W ω)) = moveVar k (fun ω j => C j ω) := by
      funext ω j
      exact congrFun (c2 j) ω
    have hAddLeZ_2 : Indep (fun ω j => C j ω) Z := indepInProof (Iid.dependsOnGtUniv hDependsOnEqMemUniv) hJ0Impl hdis
    have := hAddLeZ_2.locInProof k
    rw [hk2Impl] at this
    rw [e]
    exact this

end ZeroFreeHalfPlane.Field
