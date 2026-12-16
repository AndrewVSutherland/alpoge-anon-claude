module
public import P.PrimeDigitModels.StableGLModPrimePower.SeqCone
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Cone.ModelValuationSubringCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem existsSubmodule_3 {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) :
    ∃ EsImpl : ℕ → MixedSampleSpace → Γ, EsImpl 0 = E ∧ IsDenseEqvTheory_2.SubmoduleSubmoduleIndepCondition EsImpl := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  have fr := fun I : Finset MixedAlphabetIndex => InjInjectivePadicValNatData.existsSubmoduleDisjoint Γ I
  choose F J hdisj hunif hDepPos_3 using fr
  let acc : ℕ → Finset MixedAlphabetIndex := fun k => Nat.rec I₀ (fun _ A => A ∪ J A) k
  let EsImpl : ℕ → MixedSampleSpace → Γ := fun k => Nat.casesOn k E fun k => F (acc k)
  let Js : ℕ → Finset MixedAlphabetIndex := fun k => Nat.casesOn k I₀ fun k => J (acc k)
  have hsub : ∀ k, Js k ⊆ acc k := by
    intro k
    cases k with
    | zero => exact subset_rfl
    | succ k => exact Finset.subset_union_right
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k => Finset.subset_union_left
  have hlt : ∀ i j, i < j → Disjoint (Js i) (Js j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj (acc k))
  have hd : ∀ k, DependsOn (EsImpl k) {x | x ∈ Js k} := by
    intro k
    cases k with
    | zero => exact hI₀
    | succ k => exact hDepPos_3 (acc k)
  have hu : ∀ k, IsUniformLocal (EsImpl k) := by
    intro k
    cases k with
    | zero => exact hE
    | succ k => exact hunif (acc k)
  refine ⟨EsImpl, rfl, ?_⟩
  intro σ _ _ i
  refine iffCardSubmoduleIndep.2 ⟨fun α => hu (i α),
    ExportDependsOnTheory.keyInductionOn (I := fun α => Js (i α)) (fun α => hd (i α)) ?_⟩
  intro α β hαβ
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

end ZeroFreeHalfPlane.Cone.ModelValuationSubringCondition
