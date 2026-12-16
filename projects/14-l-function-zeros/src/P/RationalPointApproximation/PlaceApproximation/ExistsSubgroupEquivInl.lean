module

public import P.RationalPointApproximation.PlaceApproximation.ArithmeticAction
public import P.RationalPointApproximation.PlaceApproximation.EquivPerm

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.LeftLePairPairUnpairTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsSubgroupEquivInl {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} (s : MvPolynomialSmallAevalIsLeftData h p) (J₀ : Finset MixedAlphabetIndex)
    (hs : ∀ z ∈ s.logDetEqMax, RenamingDisjointCondition J₀ z) {I₀ J : Finset MixedAlphabetIndex} (hIJ : Disjoint I₀ J) :
    ∃ σ : renamingGroup MixedAlphabetIndex, (h.aevalEqValuationSubring p).shiftBoundSubtype σ s.mvPolynomialEqAeval = s.mvPolynomialEqAeval ∧
      (∀ x : h.W.M.F, RenamingDisjointCondition I₀ x → σ • (inlInProof_7 h.toExt).φ x = (inlInProof_7 h.toExt).φ x) ∧
      ∃ labOfApply : Finset MixedAlphabetIndex, AtTopHQCondition labOfApply ∧ Disjoint labOfApply J₀ ∧
        ∀ x : h.W.M.F, RenamingDisjointCondition J x → RenamingDisjointCondition labOfApply (σ • (inlInProof_7 h.toExt).φ x) := by
  classical
  let signIdentity_11 : h.W.M.F → Finset MixedAlphabetIndex := fun z => if hz : z ∈ s.logDetEqMax then (s.signIdentity z hz).choose else ∅
  have hToExt_7 : ∀ z ∈ s.logDetEqMax, AtTopHQCondition (signIdentity_11 z) ∧ RenamingDisjointCondition (signIdentity_11 z) z := fun z hz => by
    simp only [signIdentity_11, dif_pos hz]
    exact (s.signIdentity z hz).choose_spec
  let D : Finset MixedAlphabetIndex := J.image (MixedAlphabetIndex.supIdentity 0)
  let A : Finset MixedAlphabetIndex := J₀ ∪ (I₀ ∪ J).image (MixedAlphabetIndex.supIdentity 0) ∪ s.logDetEqMax.toFinset.biUnion signIdentity_11
  let c : ℕ := A.sup Prod.snd + 1
  have hA : ∀ n ∈ A, n.2 < c := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hn)
  have hDA : D ⊆ A := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨m, Finset.mem_union_right _ hm, rfl⟩))
  have hc : ∀ n ∈ D, n.2 < c := fun n hn => hA n (hDA hn)
  have hoff : ∀ n, MixedAlphabetIndex.supIdentity c n ∉ A := fun n hn =>
    absurd (hA _ hn) (not_lt.2 (Nat.left_le_pair c n.2))
  obtain ⟨σ, hσ⟩ := existsSubgroupEquivImage D hc
  have hAevalIdentity_4 : Renaming σ.1 (D ∪ D.image (MixedAlphabetIndex.supIdentity c)) := (EquivPermCondition.renaming hσ).1
  have hJA : Disjoint (D.image (MixedAlphabetIndex.supIdentity c)) A := by
    rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hoff m hnA
  have hdisj : ∀ I : Finset MixedAlphabetIndex, I ⊆ A → Disjoint I D → Disjoint I (D ∪ D.image (MixedAlphabetIndex.supIdentity c)) :=
    fun I hI hID => Finset.disjoint_union_right.2 ⟨hID, (hJA.mono_right hI).symm⟩
  have hz : ∀ z ∈ s.logDetEqMax, σ • z = z := fun z hz => by
    obtain ⟨hF, hL⟩ := hToExt_7 z hz
    refine hL σ _ hAevalIdentity_4 (hdisj _ ?_ ?_)
    · intro n hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, List.mem_toFinset.2 hz, hn⟩)
    · rw [Finset.disjoint_left]
      intro n hn hnDImpl
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hnDImpl
      exact hF _ hn m rfl
  have hFilterIdentity_2 : ∀ (l : List h.W.M.F) (n : (h.detEqFromCols p).T.toLatticeSystem.X), (∀ z ∈ l, σ • z = z) →
      (h.aevalEqValuationSubring p).shiftBoundSubtype σ n = n →
        (h.aevalEqValuationSubring p).shiftBoundSubtype σ (l.foldl (mvPolynomialEqLam (h.detEqFromCols p)) n) = l.foldl (mvPolynomialEqLam (h.detEqFromCols p)) n := by
    intro l
    induction l with
    | nil => intro n _ hn; exact hn
    | cons z l ih =>
      intro n hl hn
      simp only [List.foldl_cons]
      apply ih _ (fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))
      rw [hnAppEq (h.detEqFromCols p) (h.aevalEqValuationSubring p) ⟨h.W.act, h.W.rank_act⟩ (h.actIdentity_2 p), hn]
      congr 1
      exact hl z (by simp)
  refine ⟨σ, hFilterIdentity_2 s.logDetEqMax L2Point.o hz ((h.aevalEqValuationSubring p).baseIdentityMulActionEq σ), ?_, D.image (MixedAlphabetIndex.supIdentity c), ?_, ?_, ?_⟩
  · intro x hx
    have hl := imageSupIdentity (hd := denseInProof_6 h.toExt) hx
    refine hl σ _ hAevalIdentity_4 (hdisj _ ?_ ?_)
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_union_left _ hm, rfl⟩))
    · rw [Finset.disjoint_left]
      intro n hn hnDImpl
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', hm', he⟩ := Finset.mem_image.1 hnDImpl
      obtain rfl := (MixedAlphabetIndex.supIdentityIff he).2
      exact Finset.disjoint_left.1 hIJ hm hm'
  · intro n hn m he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hn
    exact Nat.succ_ne_zero _ (MixedAlphabetIndex.supIdentityIff he).1.symm
  · exact hJA.mono_right (fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ hn))
  · intro x hx
    have hl := imageSupIdentity (hd := denseInProof_6 h.toExt) hx
    have h2 := RenamingDisjointCondition.elimNeZero (I := ∅) (I₁ := D) (by rw [Finset.empty_union]; exact hl) hσ
      (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at h2
    exact h2

end ArtinLSeries.PlaceApproximation.LeftLePairPairUnpairTheory
