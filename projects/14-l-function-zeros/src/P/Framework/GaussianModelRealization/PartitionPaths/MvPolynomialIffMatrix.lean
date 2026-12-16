module

public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace SdiffDisjointDisjointSdiffTheory

private theorem valuationBound_82 {I : Finset MixedAlphabetIndex} {ω ω' : SampleSpace MixedAlphabetIndex} (h : ∀ n ∈ I, ω n = ω' n) :
    coordinatePartition I ω ω' := funext fun n => h n n.2

theorem renamingEq {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (ω : SampleSpace MixedAlphabetIndex) {n : MixedAlphabetIndex} (hn : n ∉ S) : g ω n = ω n :=
  congrFun (hg.1 ω) ⟨n, hn⟩

theorem valuationBound_68 {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S I : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : SampleSpace MixedAlphabetIndex) : coordinatePartition I (g ω) ω :=
  valuationBound_82 fun _ hn => renamingEq hg ω (Finset.disjoint_right.1 hd hn)

private theorem valuationBoundEq_2 {g h : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S T : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : SampleSpace MixedAlphabetIndex) {n : MixedAlphabetIndex} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  by_cases hS : n ∈ S
  · exact (congrFun (hg.2 _ _ (valuationBound_68 hh hd.symm ω)) ⟨n, hS⟩).trans
      (renamingEq hh _ hn).symm
  · simp [renamingEq hg _ hS, renamingEq hh _ hn]

theorem mulIdentity_242 {g h : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S T : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  refine Equiv.ext fun ω => funext fun n => ?_
  by_cases hn : n ∈ T
  · exact (valuationBoundEq_2 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact valuationBoundEq_2 hg hh hd ω hn

theorem renamingI {s g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {T T' : Finset MixedAlphabetIndex} (hg : Renaming g T)
    (sinInProof_4 : (coordinatePartition T).move s = coordinatePartition T') (hoff : (outsidePartition T).move s = outsidePartition T') :
    Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← sinInProof_4, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · have := hg.1 (s⁻¹ ω)
    rwa [← s.symm_apply_apply (g _)] at this
  · have := hg.2 _ _ e
    rwa [← s.symm_apply_apply (g (s.symm ω)), ← s.symm_apply_apply (g (s.symm ω'))] at this

theorem valuationBoundBound {I J : Finset MixedAlphabetIndex} (h : I ⊆ J) : coordinatePartition J ≤ coordinatePartition I :=
  fun _ _ hab => valuationBound_82 fun n hn => congrFun hab ⟨n, h hn⟩

theorem renamingLe {Z Z' : SamplePartition MixedAlphabetIndex} (h : Z ≤ Z') : adjoinLeSubmodule Z ≤ adjoinLeSubmodule Z' :=
  fun _ hg ω => h (hg ω)

variable (I I' : Finset MixedAlphabetIndex)

def mvPolynomialIffMatrix (S : Finset MixedAlphabetIndex) : Subgroup (renamingGroup MixedAlphabetIndex) :=
  adjoinLeSubmodule (coordinatePartition (I ∩ I')) ⊓ (subgroupEquiv_7 (S \ (I \ I'))).subgroupOf (renamingGroup MixedAlphabetIndex)

variable {I I'}

theorem valuationBoundIff_3 {S : Finset MixedAlphabetIndex} {g : renamingGroup MixedAlphabetIndex} :
    g ∈ mvPolynomialIffMatrix I I' S ↔ g ∈ adjoinLeSubmodule (coordinatePartition (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) :=
  Iff.rfl

theorem monotoneInProof_23 : Monotone (mvPolynomialIffMatrix I I') := fun _ _ hST _ hg =>
  valuationBoundIff_3.2 ⟨(valuationBoundIff_3.1 hg).1,
    (valuationBoundIff_3.1 hg).2.mono (Finset.sdiff_subset_sdiff hST subset_rfl)⟩

theorem valuationBoundBound_6 (S : Finset MixedAlphabetIndex) : mvPolynomialIffMatrix I I' S ≤ adjoinLeSubmodule (coordinatePartition I) := by
  intro g hg ω
  obtain ⟨h₁, h₂⟩ := valuationBoundIff_3.1 hg
  refine valuationBound_82 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact congrFun (h₁ ω) ⟨n, Finset.mem_inter.2 ⟨hn, hn'⟩⟩
  · exact renamingEq h₂ ω (by simp [hn, hn'])

theorem sMemValuationBound (S : Finset MixedAlphabetIndex) {g : renamingGroup MixedAlphabetIndex} (hg : g ∈ adjoinLeSubmodule (coordinatePartition (I ∩ I'))) :
    ∃ s : renamingGroup MixedAlphabetIndex, s ∈ adjoinLeSubmodule (coordinatePartition I') ∧ (∀ h ∈ mvPolynomialIffMatrix I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ mvPolynomialIffMatrix I I' S' := by
  obtain ⟨B, hB⟩ := g.2
  obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := nIdentity_4 (I \ I') (I ∪ I' ∪ S ∪ B)
  obtain ⟨t, ht, -, homogeneousComponentMemMove⟩ :=
    renamingEqValuationBound σ (fun n => congrArg (· + 2) (hsize n)) _ hfix
  have hI' : Disjoint (I \ I' ∪ (I \ I').image σ) I' :=
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hdisj.mono_right fun x hx => by simp [hx]⟩
  let s : renamingGroup MixedAlphabetIndex := ⟨t, ⟨_, ht⟩⟩
  have hs : s ∈ adjoinLeSubmodule (coordinatePartition (I ∩ I')) :=
    fun ω => valuationBound_68 ht (hI'.mono_right Finset.inter_subset_right) ω
  refine ⟨s, fun ω => valuationBound_68 ht hI' ω, fun h hh => Subtype.ext ?_, B.image σ, ?_⟩
  · refine mulIdentity_242 ht (valuationBoundIff_3.1 hh).2
      (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hdisj.mono_right fun x hx => ?_⟩)
    simp [(Finset.mem_sdiff.1 hx).1]
  · refine valuationBoundIff_3.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs), ?_⟩
    refine (renamingI hB (homogeneousComponentMemMove B).1 (homogeneousComponentMemMove B).2).mono
      fun x hx => Finset.mem_sdiff.2 ⟨hx, fun hJImpl => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have back : σ (σ n) = n := by rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
    exact Finset.disjoint_left.1 hdisj (back ▸ Finset.mem_image_of_mem σ hJImpl) (by simp [hn])

end SdiffDisjointDisjointSdiffTheory
end ArithmeticProofFramework
