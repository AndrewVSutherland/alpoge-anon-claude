module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound3
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
public import P.GaloisReductionEstimates.CoordinateRenamings.PairwiseLeFoldr2
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {σ : Type}


theorem submoduleMatrixFoldr {Γ : Type} (Z : MixedSampleSpace → Γ) (u : σ → h.W.M.F) (l : List σ) (hu : ∀ j ∈ l, IsFixedByStabilizer Z (u j)) :
    IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (submoduleMatrixIsClosed Z).1.zero
  | cons j l ih =>
    exact (submoduleMatrixIsClosed Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem matrixConditionFoldr (u : σ → h.W.M.F) (hu : ∀ j, IsPolarToInvariants (u j)) (l : List σ) :
    IsPolarToInvariants ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact fun _ _ => by simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.isClosedMatrixCondition.2.1 _ _ (hu j) ih

theorem submoduleMatrixSubmoduleSize_3 {I K : Finset MixedAlphabetIndex} {x : h.W.M.F} (hx : IsFixedByStabilizer (submoduleSize I) x) (hIK : I ⊆ K) : IsFixedByStabilizer (submoduleSize K) x :=
  hx.mono (ILeSqrtOfSqLeTheory.submoduleSize_2 ((ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize I).mono (by exact_mod_cast hIK)))

variable [DecidableEq σ]

theorem matrixConditionLeFoldr (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {y : h.W.M.F} (hy : y.firstMoment = 0) (u : σ → h.W.M.F)
    (I : σ → Finset MixedAlphabetIndex) (hu : ∀ j, QuantitativeCondition h (u j)) (huf : ∀ j, IsFixedByStabilizer (submoduleSize (I j)) (u j))
    (hu0 : ∀ j, IsPolarToInvariants (u j)) (S : Set σ) (hyuImpl : ∀ j ∈ S, conePairing y (u j) = 0) :
    ∀ (l : List σ) (K : Finset MixedAlphabetIndex) (x : h.W.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → IsFixedByStabilizer (submoduleSize K) x → IsPolarToInvariants x →
      (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval x) ≤ (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  haveI := h.toExt.isDense
  induction l with
  | nil => intro K x _ _ _ _ _; simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr
      ⟨hK j (by simp), (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hK k (by simp [List.mem_toFinset.mp hk])⟩
    have hSubmoduleMatrixEqSubsetUnionLeft : IsFixedByStabilizer (submoduleSize (I j ∪ l.toFinset.biUnion I)) (u j) := submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_left
    have hFLeM_2 : IsFixedByStabilizer (submoduleSize (I j ∪ l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      submoduleMatrixFoldr _ u l fun k hk => submoduleMatrixSubmoduleSize_3 (huf k)
        ((Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans Finset.subset_union_right)
    have hassoc := (distIdentity_3 (ZeroFreeHalfPlane.indepSubmoduleSize hKM) hx0 hx hSubmoduleMatrixEqSubsetUnionLeft hFLeM_2).2
    rw [hassoc]
    obtain ⟨a, ha1Impl, ha2Impl⟩ := hu j
    have hJLeK : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := matrixBound_13 hI p (ZeroFreeHalfPlane.indepSubmoduleSize hJLeK) ha1Impl (by rw [ha2Impl]; exact huf j) hx hx0.eNNRealLeBall hy
    rw [ha2Impl, hyuImpl j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((submoduleMatrixIsClosed _).1.box _ (submoduleMatrixSubmoduleSize_3 hx Finset.subset_union_left) _
        (submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_right)) (h.isClosedMatrixCondition.2.1 _ _ hx0 (hu0 j)))

theorem pairwiseLeFoldr (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {y : h.W.M.F} (hy : y.firstMoment = 0) (u : σ → h.W.M.F)
    (I : σ → Finset MixedAlphabetIndex) (hu : ∀ j, QuantitativeCondition h (u j)) (huf : ∀ j, IsFixedByStabilizer (submoduleSize (I j)) (u j))
    (hu0 : ∀ j, IsPolarToInvariants (u j)) (i : σ) (hyuImpl : ∀ j, j ≠ i → conePairing y (u j) = 0) (J : Finset MixedAlphabetIndex) (ρ : h.W.M.F)
    (hρ : IsFixedByStabilizer (submoduleSize J) ρ) (kInProof : IsPolarToInvariants ρ) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (u i ⊞₂ ρ)) ≤
        (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  haveI := h.toExt.isDense
  induction l with
  | nil => intro hi; simp at hi
  | cons j l ih =>
    intro hi hnd hJImpl hp
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    have hJlImpl : Disjoint J (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hJImpl k (by simp [List.mem_toFinset.mp hk])
    have hjl : Disjoint (I j) (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hDisjointIdentity : Disjoint J (I j) := hJImpl j (by simp)
    have depInProof_134 : IsFixedByStabilizer (submoduleSize (l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      submoduleMatrixFoldr _ u l fun k hk => submoduleMatrixSubmoduleSize_3 (huf k) (Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk))
    have hF0 := matrixConditionFoldr u hu0 l
    by_cases hji : j = i
    · subst hji
      have hM : Disjoint J (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr ⟨hDisjointIdentity, hJlImpl⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := boxMidIdentityEq _ _
          _ = (ρ ⊞₂ u j) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 :=
            (distIdentity_3 (ZeroFreeHalfPlane.indepSubmoduleSize hM) kInProof hρ (submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_left)
              (submoduleMatrixSubmoduleSize_3 depInProof_134 Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [boxMidIdentityEq ρ (u j)]
      rw [he]
      exact matrixConditionLeFoldr hI p hy u I hu huf hu0 {k | k ≠ j} (fun k hk => hyuImpl k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, hJImpl k (by simp [hk])⟩) hp.2
        ((submoduleMatrixIsClosed _).1.box _ (submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_left) _
          (submoduleMatrixSubmoduleSize_3 hρ Finset.subset_union_right)) (h.isClosedMatrixCondition.2.1 _ _ (hu0 j) kInProof)
    · have hilImpl : i ∈ l := by
        rcases List.mem_cons.mp hi with h' | h'
        · exact absurd h'.symm hji
        · exact h'
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨hJlImpl, hDisjointIdentity⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [boxMidIdentityEq _ ρ, boxMidIdentityEq (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (distIdentity_3 (ZeroFreeHalfPlane.indepSubmoduleSize hM) kInProof hρ (submoduleMatrixSubmoduleSize_3 depInProof_134 Finset.subset_union_left)
              (submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [boxMidIdentityEq ρ]
      rw [he]
      obtain ⟨a, ha1Impl, ha2Impl⟩ := hu j
      have hJLeK : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, hDisjointIdentity.symm⟩
      have hoff := matrixBound_13 hI p (ZeroFreeHalfPlane.indepSubmoduleSize hJLeK) ha1Impl (by rw [ha2Impl]; exact huf j)
        ((submoduleMatrixIsClosed _).1.box _ (submoduleMatrixSubmoduleSize_3 depInProof_134 Finset.subset_union_left) _ (submoduleMatrixSubmoduleSize_3 hρ Finset.subset_union_right))
        (h.isClosedMatrixCondition.2.1 _ _ hF0 kInProof).eNNRealLeBall hy
      rw [ha2Impl, hyuImpl j hji, add_zero] at hoff
      exact (ih hilImpl hnd.2 (fun k hk => hJImpl k (by simp [hk])) hp.2).trans hoff

end ZeroFreeHalfPlane.Field.QuantitativeImpl
