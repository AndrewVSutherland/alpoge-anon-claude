import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

namespace SiegelModularVarieties.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

private lemma wSubsetX {W : Set A} (hW : ClosedImpl X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma closedInProof_29 {Y Z : Set A} (hY : ClosedImpl X 𝓕 Y) (hZImpl : ClosedImpl X 𝓕 Z) :
    ClosedImpl X 𝓕 (Y ∩ Z) := by
  obtain ⟨T, hT, rfl⟩ := hY
  obtain ⟨U, hU, rfl⟩ := hZImpl
  refine ⟨T ∪ U, Set.union_subset hT hU, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hX, hT⟩, -, hU⟩
    exact ⟨hX, fun f hf => hf.elim (hT f) (hU f)⟩
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun f hf => h f (Or.inl hf)⟩, hX, fun f hf => h f (Or.inr hf)⟩

private lemma wSubsetY_2 (hN : EmptyClosedUnionDimData X 𝓕) (𝒞 : Set (Set A))
    (h𝒞 : 𝒞.Finite) (hc : ∀ Y ∈ 𝒞, ClosedImpl X 𝓕 Y) :
    ClosedImpl X 𝓕 (⋃₀ 𝒞) ∧ ∀ W, Subvariety X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y := by
  obtain ⟨t, rfl⟩ := h𝒞.exists_finset_coe
  clear h𝒞
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hN.empty, fun W hW hsub => ?_⟩
    obtain ⟨x, hx⟩ := hW.2.1
    simpa using hsub hx
  | insert a t ha ih =>
    simp only [Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp] at hc ⊢
    obtain ⟨hclImpl, hsub⟩ := ih hc.2
    rw [Set.sUnion_insert]
    refine ⟨hN.union _ _ hc.1 hclImpl, fun W hW hWsubImpl => ?_⟩
    rcases hW.2.2 _ _ hc.1 hclImpl hWsubImpl with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨Y, hY, hWY⟩ := hsub W hW h
      exact ⟨Y, Or.inr hY, hWY⟩

private lemma closedConditionIdentity_4 (hN : EmptyClosedUnionDimData X 𝓕) (W : Set A) (hW : ClosedImpl X 𝓕 W) :
    ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ W) ∧ W = ⋃₀ 𝒟 := by
  by_contra hNeInProof
  obtain ⟨Y, ⟨hLocGt, hY⟩, hminImpl⟩ := hN.wf
    {Y | ClosedImpl X 𝓕 Y ∧ ¬ ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ Y) ∧
      Y = ⋃₀ 𝒟} ⟨W, hW, hNeInProof⟩ (fun Y hY => hY.1)
  apply hY
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · exact ⟨∅, Set.finite_empty, by simp, by simp⟩
  by_cases hirr : ∀ Y₁ Y₂, ClosedImpl X 𝓕 Y₁ → ClosedImpl X 𝓕 Y₂ → Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂
  · refine ⟨{Y}, Set.finite_singleton Y, fun D hD => ?_, (Set.sUnion_singleton Y).symm⟩
    rw [Set.mem_singleton_iff.mp hD]
    exact ⟨⟨hLocGt, hYne, hirr⟩, le_rfl⟩
  push Not at hirr
  obtain ⟨Y₁, Y₂, h₁, h₂, hsub, hn₁, hn₂⟩ := hirr
  have cover : ∀ Z, ClosedImpl X 𝓕 Z → ¬ Y ⊆ Z → ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧
      (∀ D ∈ 𝒟, Subvariety X 𝓕 D ∧ D ⊆ Y ∩ Z) ∧ Y ∩ Z = ⋃₀ 𝒟 := by
    intro Z hZImpl algebraMapInProof_154
    by_contra hno
    have hle := hminImpl ⟨closedInProof_29 hLocGt hZImpl, hno⟩ Set.inter_subset_left
    exact algebraMapInProof_154 fun x hx => (hle hx).2
  obtain ⟨ptrInProof, hf₁, hPowBound_73, he₁⟩ := cover Y₁ h₁ hn₁
  obtain ⟨andInProof, hf₂, hPowBound_75, he₂⟩ := cover Y₂ h₂ hn₂
  refine ⟨ptrInProof ∪ andInProof, hf₁.union hf₂, ?_, ?_⟩
  · rintro D (hD | hD)
    · exact ⟨(hPowBound_73 D hD).1, (hPowBound_73 D hD).2.trans Set.inter_subset_left⟩
    · exact ⟨(hPowBound_75 D hD).1, (hPowBound_75 D hD).2.trans Set.inter_subset_left⟩
  · rw [Set.sUnion_union, ← he₁, ← he₂, ← Set.inter_union_distrib_left,
      Set.inter_eq_left.mpr hsub]

private lemma maximalIdentity (hN : EmptyClosedUnionDimData X 𝓕) (W : Set A) (hW : ClosedImpl X 𝓕 W) :
    {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
      W = ⋃₀ {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y} := by
  obtain ⟨𝒟, hf, hD, he⟩ := closedConditionIdentity_4 hN W hW
  have hclImpl : ∀ D ∈ 𝒟, ClosedImpl X 𝓕 D := fun D hD' => (hD D hD').1.1
  have key : ∀ M, Maximal (· ∈ 𝒟) M → Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) M := by
    intro M hM
    refine ⟨hD M hM.1, fun Y hY hMLeY => ?_⟩
    obtain ⟨D, hD', hYEqMul⟩ := (wSubsetY_2 hN 𝒟 hf hclImpl).2 Y hY.1
      (he ▸ hY.2)
    exact hYEqMul.trans (hM.2 hD' (hMLeY.trans hYEqMul))
  refine ⟨hf.subset fun M hM => ?_, ?_⟩
  · obtain ⟨D, hD', algebraMapInProof_159⟩ := (wSubsetY_2 hN 𝒟 hf hclImpl).2 M hM.1.1
      (he ▸ hM.1.2)
    have hclosedInProof_2 : D ⊆ M := hM.2 (hD D hD') algebraMapInProof_159
    exact (Set.Subset.antisymm algebraMapInProof_159 hclosedInProof_2) ▸ hD'
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun M hM => hM.1.2)
    rw [he] at hx
    obtain ⟨D, hD', hxD⟩ := hx
    obtain ⟨M, hclosedInProof_2, hM⟩ := hf.exists_le_maximal hD'
    exact ⟨M, key M hM, hclosedInProof_2 hxD⟩

private lemma bddAboveMonotone (hN : EmptyClosedUnionDimData X 𝓕) (W : Set A) : BddAbove (chains X 𝓕 W) :=
by
  refine BddAbove.mono ?_ hN.bdd
  rintro _ ⟨c, hc, hcWImpl⟩
  exact ⟨c, hc, fun i => ⟨(hcWImpl i).1, wSubsetX (hcWImpl i).1.1⟩⟩

private lemma dimBound_9 (hN : EmptyClosedUnionDimData X 𝓕) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le_csSup' (bddAboveMonotone hN W') fun _ ⟨c, hc, hcWImpl⟩ =>
    ⟨c, hc, fun i => ⟨(hcWImpl i).1, (hcWImpl i).2.trans h⟩⟩

private lemma isGreatestMonotone (hN : EmptyClosedUnionDimData X 𝓕) {W : Set A} (hW : Subvariety X 𝓕 W) :
    IsGreatest (chains X 𝓕 W) (dim X 𝓕 W) := by
  have hNeInProof : (chains X 𝓕 W).Nonempty :=
    ⟨0, fun _ => W, fun i j hij => absurd hij (by omega), fun _ => ⟨hW, le_rfl⟩⟩
  exact ⟨Nat.sSup_mem hNeInProof (bddAboveMonotone hN W), fun _ hm => le_csSup (bddAboveMonotone hN W) hm⟩

private lemma addMemMonotone {W W' : Set A} {n : ℕ} (hn : n ∈ chains X 𝓕 W)
    (hW' : Subvariety X 𝓕 W') (h : W ⊂ W') : n + 1 ∈ chains X 𝓕 W' := by
  obtain ⟨c, hc, hcWImpl⟩ := hn
  let c' : Fin (n + 2) → Set A := Fin.snoc (α := fun _ => Set A) c W'
  refine ⟨c', fun i j hij => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [c'] using Set.ssubset_of_subset_of_ssubset (hcWImpl k).2 h
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast l => simpa [c'] using hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction i using Fin.lastCases with
    | last => simpa [c'] using hW'
    | cast k => simpa [c'] using ⟨(hcWImpl k).1, (hcWImpl k).2.trans h.subset⟩

private lemma dimStrictBound_4 (hN : EmptyClosedUnionDimData X 𝓕) {W W' : Set A} (hW : Subvariety X 𝓕 W)
    (hW' : Subvariety X 𝓕 W') (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' :=
  Nat.lt_of_succ_le
    (le_csSup (bddAboveMonotone hN W') (addMemMonotone (isGreatestMonotone hN hW).1 hW' h))

theorem submoduleMatrix_43 : submoduleMatrix := by
  intro A X 𝓕 hN
  exact ⟨fun _ _ => closedInProof_29, maximalIdentity hN,
    wSubsetY_2 hN, fun _ _ => dimBound_9 hN,
    fun _ hW => ⟨isGreatestMonotone hN hW, fun _ hW' => dimStrictBound_4 hN hW hW'⟩⟩

end SiegelModularVarieties.F
