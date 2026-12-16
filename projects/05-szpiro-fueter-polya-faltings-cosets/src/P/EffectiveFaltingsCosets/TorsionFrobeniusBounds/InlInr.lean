module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_5
open Arithmetic.V.EffectiveForm

theorem isTranscendenceBasisInProof_9 {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K] [Algebra E K]
    [Algebra.IsAlgebraic ℚ E] {ι : Type} {x : ι → K} (h : IsTranscendenceBasis E x) : IsTranscendenceBasis ℚ x :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ E).2 h

namespace EmptyMemPowersetUnionInsertTheory

variable {K : Type} [Field K] [CharZero K] {J : Type} {n : ℕ}

def inlInr_75 (A : Finset J) (T' : Finset (Fin n)) : Set (J ⊕ Fin n) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set (Fin n))

theorem elimEqRange (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n)) :
    Sum.elim Y ξ '' inlInr_75 A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [inlInr_75, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem algebraicIndependentGt_8 (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n))
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (inlInr_75 A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → inlInr_75 A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end EmptyMemPowersetUnionInsertTheory

open EmptyMemPowersetUnionInsertTheory in
theorem cardIdentity_66 {K : Type} [Field K] [CharZero K] {J : Type} [Fintype J] (Y : J → K) {n : ℕ}
    (ξ : Fin n → K) (T : Finset (Fin n)) (hT : IsTranscendenceBasis ℚ fun t : T => ξ t) :
    ∃ (A : Finset J) (T' : Finset (Fin n)), T' ⊆ T ∧ A.card + T'.card = T.card ∧
      IsTranscendenceBasis ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) ∧
      ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
  classical
  obtain ⟨A, hA, hSubmoduleSpan_5⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset J => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (inlInr_75 A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [inlInr_75, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have coeffInProof_62 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (inlInr_75 A ∅) := (Finset.mem_filter.1 hA).2
  have hIsAlgebraicEqBy_6 : ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
    intro j
    rw [gen, IntermediateField.isAlgebraic_adjoin_iff]
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' inlInr_75 A ∅ := by
      rw [elimEqRange]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra htrImpl
      have hinsImpl : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (inlInr_75 (insert j A) ∅) := by
        have : inlInr_75 (insert j A) (∅ : Finset (Fin n)) = insert (Sum.inl j) (inlInr_75 A ∅) := by
          simp [inlInr_75, Set.image_insert_eq]
        rw [this]
        exact coeffInProof_62.insert (by rw [← hr]; exact htrImpl)
      have := hSubmoduleSpan_5 (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hinsImpl⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨T', hExistsMaxImage_5, hExistsMaxImage_6⟩ := Finset.exists_max_image
    (T.powerset.filter fun T' => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (inlInr_75 A T')) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, coeffInProof_62⟩⟩
  obtain ⟨hHTIdentity, hHP_13⟩ := Finset.mem_filter.1 hExistsMaxImage_5
  rw [Finset.mem_powerset] at hHTIdentity
  have hB := algebraicIndependentGt_8 Y ξ A T' hHP_13
  set B := Sum.elim (fun j : A => Y j) fun t : T' => ξ t
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range B)) K := by
    rw [hT.isAlgebraic_iff]
    rintro ⟨t, ht⟩
    by_cases hPowEqLeTrans_30 : t ∈ T'
    · exact isAlgebraic_algebraMap
        (⟨ξ t, Algebra.subset_adjoin ⟨Sum.inr ⟨t, hPowEqLeTrans_30⟩, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range B))
    · by_contra htrImpl
      have hinsImpl : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (inlInr_75 A (insert t T')) := by
        have : inlInr_75 A (insert t T') = insert (Sum.inr t) (inlInr_75 A T') := by
          simp [inlInr_75, Set.image_insert_eq, Set.union_insert]
        rw [this]
        exact hHP_13.insert (by rw [elimEqRange]; exact htrImpl)
      have := hExistsMaxImage_6 (insert t T') (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset ht hHTIdentity), hinsImpl⟩)
      rw [Finset.card_insert_of_notMem hPowEqLeTrans_30] at this
      omega
  have hbasis : IsTranscendenceBasis ℚ B := hB.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have hcard := hbasis.cardinalMk_eq hT
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at hcard
  exact ⟨A, T', hHTIdentity, hcard, hbasis, hIsAlgebraicEqBy_6⟩

end Corollaries.LogCotangent.GCondition_5
