module
public import P.EffectiveHeightBounds.KappaConstants.Kappa

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem strictMonoInProof_3 (I : Fin (n.choose s)) : StrictMono (cardOrderEmbOfFin n s I) := by
  unfold cardOrderEmbOfFin
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem rangeEqCard_2 (I : Fin (n.choose s)) :
    Set.range (cardOrderEmbOfFin n s I) = (((cardInProof_11 n s).symm I).1 : Set (Fin n)) := by
  unfold cardOrderEmbOfFin
  exact Finset.range_orderEmbOfFin _ _

theorem detSubmatrix_2 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem submatrixEqZero_2 (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hNeInProof⟩ := h
  exact det_zero_of_row_eq hNeInProof (by funext k; simp [hij])

theorem equivEqSubmatrix (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem injectiveGt_20 :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => cardOrderEmbOfFin n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (cardOrderEmbOfFin n s I) = Set.range (cardOrderEmbOfFin n s J) := by
    rw [← σ.surjective.range_comp (cardOrderEmbOfFin n s I), ← τ.surjective.range_comp (cardOrderEmbOfFin n s J), h]
  have hIJ : I = J := by
    apply (cardInProof_11 n s).symm.injective
    rw [rangeEqCard_2, rangeEqCard_2] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((strictMonoInProof_3 I).injective hi)
  subst hst
  rfl

theorem rIdentity_6 {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), cardOrderEmbOfFin n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (cardInProof_11 n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, cardOrderEmbOfFin n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (cardOrderEmbOfFin n s I) := by
      rw [rangeEqCard_2, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem detEqSubmatrix (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (cardOrderEmbOfFin n s I)).det * (B.submatrix (cardOrderEmbOfFin n s I) id).det := by
  rw [detSubmatrix_2]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (cardOrderEmbOfFin n s I)).det * (B.submatrix (cardOrderEmbOfFin n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((cardOrderEmbOfFin n s I ∘ σ) i)) * (B.submatrix (cardOrderEmbOfFin n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← equivEqSubmatrix A B (cardOrderEmbOfFin n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((cardOrderEmbOfFin n s p.1 ∘ p.2) i)) * (B.submatrix (cardOrderEmbOfFin n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ injectiveGt_20 _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := rIdentity_6 hi
          exact absurd ⟨p, hp⟩ hr
        · rw [submatrixEqZero_2 B hi, mul_zero]

theorem matrixIdentity_693 (M N : Matrix (Fin n) (Fin n) R) :
    matrixInProof_120 s (M * N) = matrixInProof_120 s M * matrixInProof_120 s N := by
  ext I J
  simp only [matrixInProof_120, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, detEqSubmatrix]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem matrixEqOne_61 : matrixInProof_120 s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [matrixInProof_120]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (cardOrderEmbOfFin n s I) (cardOrderEmbOfFin n s I) = 1 := by
      ext a b
      simp [one_apply, (strictMonoInProof_3 I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (cardOrderEmbOfFin n s I) ⊆ Set.range (cardOrderEmbOfFin n s J) := by
      intro hs
      rw [rangeEqCard_2, rangeEqCard_2, Finset.coe_subset] at hs
      apply h
      apply (cardInProof_11 n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((cardInProof_11 n s).symm J).2.trans ((cardInProof_11 n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem dimEqDet (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    dimInProof_4 (fun b => M *ᵥ u b) = matrixInProof_120 s M *ᵥ dimInProof_4 u := by
  funext I
  have key : dimInProof_4 (fun b => M *ᵥ u b) I =
      (M.submatrix (cardOrderEmbOfFin n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [dimInProof_4]
    congr 1
  rw [key, detEqSubmatrix]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [matrixInProof_120, dimInProof_4, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem matrixIdentity_99 : MatrixMatrixCondition_5 := fun _ _ _ _ M N =>
  ⟨matrixIdentity_693 M N, matrixEqOne_61, fun u => dimEqDet M u⟩

end Arithmetic.Roth.Subspace
