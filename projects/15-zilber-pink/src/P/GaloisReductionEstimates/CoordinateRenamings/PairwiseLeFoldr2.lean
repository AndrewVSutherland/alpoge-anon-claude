module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable {A : ArithmeticGaussianGeometry} {σ : Type}

theorem submoduleMatrixFoldr {Γ : Type} (Z : MixedSampleSpace → Γ) (u : σ → A.M.F) (l : List σ) (hu : ∀ j ∈ l, IsFixedByStabilizer Z (u j)) :
    IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (submoduleMatrixIsClosed Z).1.zero
  | cons j l ih =>
    exact (submoduleMatrixIsClosed Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem matrixConditionFoldr (u : σ → A.M.F) (hu : ∀ j, (u j).firstMoment = 0) (l : List σ) :
    ((l.map u).foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
  induction l with
  | nil => exact L2Filtration.valueEqZero_6
  | cons j l ih => simp only [List.map_cons, List.foldr_cons]; rw [L2Filtration.addIdentity, hu j, ih, add_zero]

theorem submoduleMatrixSubmoduleSize_3 {I K : Finset MixedAlphabetIndex} {x : A.M.F} (h : IsFixedByStabilizer (submoduleSize I) x) (hIK : I ⊆ K) : IsFixedByStabilizer (submoduleSize K) x :=
  h.mono (ILeSqrtOfSqLeTheory.submoduleSize_2 ((ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize I).mono (by exact_mod_cast hIK)))

theorem indepSubmoduleSize {K M : Finset MixedAlphabetIndex} (h : Disjoint K M) : Indep (submoduleSize K) (submoduleSize M) :=
  indepInProof (ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize K) (ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize M) h

variable [DecidableEq σ]

theorem matrixConditionLeFoldr (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.firstMoment = 0) (u : σ → A.M.F)
    (I : σ → Finset MixedAlphabetIndex) (hu : ∀ j, QuantitativeCondition A (u j)) (huf : ∀ j, IsFixedByStabilizer (submoduleSize (I j)) (u j))
    (hu0 : ∀ j, (u j).firstMoment = 0) (S : Set σ) (hyuImpl : ∀ j ∈ S, conePairing y (u j) = 0) :
    ∀ (l : List σ) (K : Finset MixedAlphabetIndex) (x : A.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → IsFixedByStabilizer (submoduleSize K) x → x.firstMoment = 0 →
      (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval x) ≤ (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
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
    have hassoc := (distIdentity_3 (indepSubmoduleSize hKM) (matrixCondition_2 hx0) hx hSubmoduleMatrixEqSubsetUnionLeft hFLeM_2).2
    rw [hassoc]
    obtain ⟨p, hp1, hp2⟩ := hu j
    have hJLeK : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := matrixBound_13 hI ℓ (indepSubmoduleSize hJLeK) hp1 (by rw [hp2]; exact huf j) hx hx0 hy
    rw [hp2, hyuImpl j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((submoduleMatrixIsClosed _).1.box _ (submoduleMatrixSubmoduleSize_3 hx Finset.subset_union_left) _
        (submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_right)) (by rw [L2Filtration.addIdentity, hx0, hu0 j, add_zero]))

theorem pairwiseLeFoldr (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.firstMoment = 0) (u : σ → A.M.F)
    (I : σ → Finset MixedAlphabetIndex) (hu : ∀ j, QuantitativeCondition A (u j)) (huf : ∀ j, IsFixedByStabilizer (submoduleSize (I j)) (u j))
    (hu0 : ∀ j, (u j).firstMoment = 0) (i : σ) (hyuImpl : ∀ j, j ≠ i → conePairing y (u j) = 0) (J : Finset MixedAlphabetIndex) (ρ : A.M.F)
    (hρ : IsFixedByStabilizer (submoduleSize J) ρ) (kInProof : ρ.firstMoment = 0) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (u i ⊞₂ ρ)) ≤
        (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  induction l with
  | nil => intro h; simp at h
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
            (distIdentity_3 (indepSubmoduleSize hM) (matrixCondition_2 kInProof) hρ (submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_left)
              (submoduleMatrixSubmoduleSize_3 depInProof_134 Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [boxMidIdentityEq ρ (u j)]
      rw [he]
      exact matrixConditionLeFoldr hI ℓ hy u I hu huf hu0 {k | k ≠ j} (fun k hk => hyuImpl k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, hJImpl k (by simp [hk])⟩) hp.2
        ((submoduleMatrixIsClosed _).1.box _ (submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_left) _
          (submoduleMatrixSubmoduleSize_3 hρ Finset.subset_union_right)) (by rw [L2Filtration.addIdentity, hu0 j, kInProof, add_zero])
    · have hilImpl : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hji
        · exact h
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨hJlImpl, hDisjointIdentity⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [boxMidIdentityEq _ ρ, boxMidIdentityEq (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (distIdentity_3 (indepSubmoduleSize hM) (matrixCondition_2 kInProof) hρ (submoduleMatrixSubmoduleSize_3 depInProof_134 Finset.subset_union_left)
              (submoduleMatrixSubmoduleSize_3 (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [boxMidIdentityEq ρ]
      rw [he]
      obtain ⟨p, hp1, hp2⟩ := hu j
      have hJLeK : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, hDisjointIdentity.symm⟩
      have hoff := matrixBound_13 hI ℓ (indepSubmoduleSize hJLeK) hp1 (by rw [hp2]; exact huf j)
        ((submoduleMatrixIsClosed _).1.box _ (submoduleMatrixSubmoduleSize_3 depInProof_134 Finset.subset_union_left) _ (submoduleMatrixSubmoduleSize_3 hρ Finset.subset_union_right))
        (by rw [L2Filtration.addIdentity, hF0, kInProof, add_zero]) hy
      rw [hp2, hyuImpl j hji, add_zero] at hoff
      exact (ih hilImpl hnd.2 (fun k hk => hJImpl k (by simp [hk])) hp.2).trans hoff

end ZeroFreeHalfPlane
