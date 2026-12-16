module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.Framework.GaussianModelRealization.PartitionPaths.Restrict
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.FiltrationSystems.ElimInr
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace PrimeNeZeroCondition_16

theorem atTopIdentity (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset MixedAlphabetIndex) :
    ∃ i ∉ L, elimBind p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => elimBind p m ι l) ⁻¹' (I : Set MixedAlphabetIndex)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (RenamingSupportSingleSubsetTheory.iffBoth.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem locEqZ_3 {Γ : Type} {h : mixedRenamingGroup} {I J : Finset MixedAlphabetIndex} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : MixedSampleSpace → Γ} (hZImpl : DependsOn Z (J : Set MixedAlphabetIndex)) : moveVar h Z = Z := by
  have symm := (ILeSqrtOfSqLeTheory.iffRenaming.1 (RenamingMemFinsetImageTheory.renamingInProof_2 hI)).1
  refine funext fun ω => hZImpl fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end PrimeNeZeroCondition_16

open PrimeNeZeroCondition_16 in
theorem disjointElimBind_2 : PrimeNeZeroCondition_16 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hiL, hRangeEqMemInsertOfMem⟩ := atTopIdentity p m ι L I
  have hd : Disjoint {elimBind p m ι i} I := Finset.disjoint_singleton_left.2 hRangeEqMemInsertOfMem
  refine ⟨i, hiL, locEqZ_3 hI hd (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
