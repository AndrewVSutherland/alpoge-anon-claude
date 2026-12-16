module
public import P.GaloisReductionEstimates.RationalPointHeights.ResidualByPow

@[expose] public section

noncomputable section
namespace ArtinLSeries.FamilyOperations.RenamingPermTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

structure RenamingKeepKeepData (g : mixedRenamingGroup) (I I' : Finset MixedAlphabetIndex) : Prop where
  supportEqAlgebraMap : Renaming g.1 (I ∪ I')
  keep : ∀ ω, ∀ n ∈ I, g.1 ω n = ω n

variable {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex}

theorem RenamingKeepKeepData.keepEquivMem (h : RenamingKeepKeepData g I I') (ω : MixedSampleSpace) : ∀ n ∈ I, g.1.symm ω n = ω n := by
  intro n hn
  have e := h.keep (g.1.symm ω) n hn
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem RenamingKeepKeepData.keepEq (h : RenamingKeepKeepData g I I') (ω : MixedSampleSpace) {n : MixedAlphabetIndex} (hn : n ∉ I ∪ I') : g.1 ω n = ω n :=
  iffElimCondition.1 (h.supportEqAlgebraMap.1 ω) n hn

theorem RenamingKeepKeepData.congr (h : RenamingKeepKeepData g I I') {ω ω' : MixedSampleSpace} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1 ω n = g.1 ω' n :=
  valuationBoundIff.1 (h.supportEqAlgebraMap.2 ω ω' (valuationBoundIff.2 hω))

theorem RenamingKeepKeepData.realZMODCondition (h : RenamingKeepKeepData g I I') {ω ω' : MixedSampleSpace} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1.symm ω n = g.1.symm ω' n :=
  valuationBoundIff.1 (h.supportEqAlgebraMap.fderivIdentity.2 ω ω' (valuationBoundIff.2 hω))

def sumMemSubmodule_2 (h : RenamingKeepKeepData g I I') (ω : MixedSampleSpace) : Equiv.Perm (SizeCarrier_4 I') where
  toFun x := submoduleSize I' (g.1 (linearIndependentIdentity I' ω x))
  invFun x := submoduleSize I' (g.1.symm (linearIndependentIdentity I' ω x))
  left_inv x := by
    have e : ∀ n ∈ I ∪ I', linearIndependentIdentity I' ω (submoduleSize I' (g.1 (linearIndependentIdentity I' ω x))) n = g.1 (linearIndependentIdentity I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [artinLSeriesEq_2 _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [artinLSeriesEq_3 _ _ h', h.keep _ n hI, artinLSeriesEq_3 _ _ h']
    funext m
    have e' := h.realZMODCondition e m.1 (Finset.mem_union_right _ m.2)
    show g.1.symm (linearIndependentIdentity I' ω (submoduleSize I' (g.1 (linearIndependentIdentity I' ω x)))) m.1 = x m
    rw [e', Equiv.symm_apply_apply, artinLSeriesEq_2 _ _ m.2]
  right_inv x := by
    have e : ∀ n ∈ I ∪ I', linearIndependentIdentity I' ω (submoduleSize I' (g.1.symm (linearIndependentIdentity I' ω x))) n = g.1.symm (linearIndependentIdentity I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [artinLSeriesEq_2 _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [artinLSeriesEq_3 _ _ h', h.keepEquivMem _ n hI, artinLSeriesEq_3 _ _ h']
    funext m
    have e' := h.congr e m.1 (Finset.mem_union_right _ m.2)
    show g.1 (linearIndependentIdentity I' ω (submoduleSize I' (g.1.symm (linearIndependentIdentity I' ω x)))) m.1 = x m
    rw [e', Equiv.apply_symm_apply, artinLSeriesEq_2 _ _ m.2]

theorem RenamingKeepKeepData.submoduleSizeIdentity_20 (h : RenamingKeepKeepData g I I') (ω : MixedSampleSpace) : submoduleSize I' (g.1 ω) = sumMemSubmodule_2 h ω (submoduleSize I' ω) := by
  show submoduleSize I' (g.1 ω) = submoduleSize I' (g.1 (linearIndependentIdentity I' ω (submoduleSize I' ω)))
  rw [submoduleSizeIdentity_12]

theorem RenamingKeepKeepData.algEq (h : RenamingKeepKeepData g I I') {ω ω' : MixedSampleSpace} (hω : ∀ n ∈ I, ω n = ω' n) : sumMemSubmodule_2 h ω = sumMemSubmodule_2 h ω' := by
  ext x m
  have e : ∀ n ∈ I ∪ I', linearIndependentIdentity I' ω x n = linearIndependentIdentity I' ω' x n := by
    intro n hn
    by_cases h' : n ∈ I'
    · rw [artinLSeriesEq_2 _ _ h', artinLSeriesEq_2 _ _ h']
    · rw [artinLSeriesEq_3 _ _ h', artinLSeriesEq_3 _ _ h']
      exact hω n ((Finset.mem_union.1 hn).resolve_right h')
  exact congrArg Fin.val (h.congr e m.1 (Finset.mem_union_right _ m.2))

theorem RenamingKeepKeepData.submoduleSizeIdentity_17 (h : RenamingKeepKeepData g I I') (ω : MixedSampleSpace) : g.1 ω = linearIndependentIdentity I' ω (sumMemSubmodule_2 h ω (submoduleSize I' ω)) := by
  funext n
  by_cases h' : n ∈ I'
  · rw [artinLSeriesEq_2 _ _ h', ← h.submoduleSizeIdentity_20]
    rfl
  · rw [artinLSeriesEq_3 _ _ h']
    by_cases hI : n ∈ I
    · exact h.keep ω n hI
    · exact h.keepEq ω (by simp [hI, h'])

theorem existsDisjoint_3 {Γ : Type} {T : MixedSampleSpace → Γ} (hT : (FamElimInrDepNilData.cardLeMul I).Is T) (hg : moveVar g T = T) :
    ∃ I' : Finset MixedAlphabetIndex, Disjoint I I' ∧ RenamingKeepKeepData g I I' := by
  obtain ⟨S, hS⟩ := (show IsRenaming g.1 from g.2)
  refine ⟨S \ I, Finset.disjoint_sdiff, ⟨hS.mono fun n hn => ?_, ?_⟩⟩
  · by_cases h : n ∈ I <;> simp [h, hn]
  · intro ω n hn
    have hk : Setoid.ker T = coordinatePartition I := ExportDependsOnTheory.setoidIff.1 hT
    have e : T (g.1 ω) = T ω := by
      have := congrFun hg (g.1 ω)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this.symm
    have hf : (coordinatePartition I) (g.1 ω) ω := by
      rw [← hk]
      exact e
    exact valuationBoundIff.1 hf n hn

theorem RenamingKeepKeepData.conj (hg : RenamingKeepKeepData g I I') (hI : Disjoint I I') {e : mixedRenamingGroup} {I₂ : Finset MixedAlphabetIndex} (he : EquivPermCondition e I' I₂)
    (hd : Disjoint I₂ (I ∪ I')) : RenamingKeepKeepData (e * g * e) I I₂ := by
  obtain ⟨τ, hτ, hinv, himgImpl, hfix⟩ := he
  have heR := (show EquivPermCondition e I' I₂ from ⟨τ, hτ, hinv, himgImpl, hfix⟩).renaming
  have hE : ∀ (ω : MixedSampleSpace) (n : MixedAlphabetIndex), e.1 ω n = ω (equivPerm_4 τ n) := fun ω n => by
    rw [hτ, ← ExportDependsOnTheory.symmApplyEqEquivEq hinv, ExportDependsOnTheory.equivPermIdentity]
  have hee : ∀ (ω : MixedSampleSpace) (n : MixedAlphabetIndex), e.1 ω (equivPerm_4 τ n) = ω n := fun ω n => by
    rw [← hE (e.1 ω) n]
    exact congrArg (fun f : mixedRenamingGroup => f.1 ω n) heR.2
  have hoff : ∀ (ω : MixedSampleSpace) (n : MixedAlphabetIndex), n ∉ I' ∪ I₂ → e.1 ω n = ω n := fun ω n hn => iffElimCondition.1 (heR.1.1 ω) n hn
  have hI₂ : ∀ n ∈ I', equivPerm_4 τ n ∈ I₂ := fun n hn => himgImpl ▸ Finset.mem_image_of_mem _ hn
  have hI₁ : ∀ n ∈ I₂, equivPerm_4 τ n ∈ I' := fun n hn => by
    rw [← himgImpl] at hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [hinv]
    exact hk
  have hnI : ∀ n ∈ I, n ∉ I' ∪ I₂ := fun n hn h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hI hn h
    · exact Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hn)
  have hmul : ∀ ω : MixedSampleSpace, (e * g * e).1 ω = e.1 (g.1 (e.1 ω)) := fun ω => rfl
  refine ⟨renamingInProof_6 (fun ω n hn => ?_) (fun ω ω' h n hn => ?_), fun ω n hn => ?_⟩
  · rw [hmul]
    have hn₂ : n ∉ I₂ := fun h => hn (Finset.mem_union_right _ h)
    have hInfinitePlace_3 : n ∉ I := fun h => hn (Finset.mem_union_left _ h)
    by_cases h₁ : n ∈ I'
    · have hm : equivPerm_4 τ n ∉ I ∪ I' := Finset.disjoint_left.1 hd (hI₂ n h₁)
      rw [hE, hg.keepEq _ hm, hee]
    · have hn' : n ∉ I' ∪ I₂ := by simp [h₁, hn₂]
      rw [hoff _ n hn', hg.keepEq  _ (by simp [hInfinitePlace_3, h₁]), hoff _ n hn']
  · have h1 : ∀ k ∈ I ∪ I', e.1 ω k = e.1 ω' k := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [hoff _ k (hnI k hk), hoff _ k (hnI k hk)]
        exact h k (Finset.mem_union_left _ hk)
      · rw [hE, hE]
        exact h _ (Finset.mem_union_right _ (hI₂ k hk))
    have h2 := hg.congr h1
    rw [hmul, hmul]
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [hoff _ n (hnI n hn), hoff _ n (hnI n hn)]
      exact h2 n (Finset.mem_union_left _ hn)
    · rw [hE, hE]
      exact h2 _ (Finset.mem_union_right _ (hI₁ n hn))
  · rw [hmul, hoff _ n (hnI n hn), hg.keep _ n hn, hoff _ n (hnI n hn)]

end ArtinLSeries.FamilyOperations.RenamingPermTheory
