module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace

private theorem existsUnivFilter_4 {R ι : Type} [AddCommGroup R] [Fintype ι]
    [DecidableEq ι] (y : ι → R) (hsum : ∑ i, y i = 0) (hNeInProof : ∃ i, y i ≠ 0) :
    ∃ I : Finset ι, CardCondition_22 y I := by
  classical
  set S : Finset ι := Finset.univ.filter (fun i => y i ≠ 0) with hS
  have hLogIdentity_10 : ∑ i ∈ S, y i = 0 := by
    rw [hS, Finset.sum_filter_ne_zero]
    exact hsum
  have hSneImpl : S.Nonempty := by
    obtain ⟨i, hi⟩ := hNeInProof
    exact ⟨i, by simp [hS, hi]⟩
  set C : Finset (Finset ι) :=
    S.powerset.filter (fun J => J.Nonempty ∧ ∑ i ∈ J, y i = 0) with hC
  have hCne : C.Nonempty := ⟨S, by simp [hC, hSneImpl, hLogIdentity_10]⟩
  obtain ⟨I, hfinComp, hHfinCompExistsMinImage⟩ := C.exists_min_image Finset.card hCne
  simp only [hC, Finset.mem_filter, Finset.mem_powerset] at hfinComp
  obtain ⟨hIS, hIneImpl, hInfinitePlaceBound⟩ := hfinComp
  have hnz : ∀ i ∈ I, y i ≠ 0 := fun i hi => by
    have := hIS hi
    simpa [hS] using this
  refine ⟨I, ?_, hnz, hInfinitePlaceBound, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by
      have := hIneImpl.card_pos
      omega)
    exact hnz i (Finset.mem_singleton_self i) (by simpa using hInfinitePlaceBound)
  · intro J hJI hJne hNatDegreeIdentity_19
    have hJC : J ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJI.subset.trans hIS, hJne, hNatDegreeIdentity_19⟩
    have h1 := hHfinCompExistsMinImage J hJC
    have h2 := Finset.card_lt_card hJI
    omega

private theorem hcardSumCongr {R ι : Type} [AddCommGroup R] {y z : ι → R}
    {I : Finset ι} (h : ∀ i ∈ I, y i = z i) (hy : CardCondition_22 y I) :
    CardCondition_22 z I := by
  obtain ⟨hcard, hnz, hsum, hminImpl⟩ := hy
  refine ⟨hcard, fun i hi => ?_, ?_, fun J hJImpl hJne => ?_⟩
  · rw [← h i hi]
    exact hnz i hi
  · rw [← Finset.sum_congr rfl h]
    exact hsum
  · rw [← Finset.sum_congr rfl fun i hi => h i (hJImpl.subset hi)]
    exact hminImpl J hJImpl hJne

private theorem iMembership_3 {R ι : Type} [AddCommGroup R] [DecidableEq R] [Fintype ι]
    [DecidableEq ι] (n : ℕ) :
    ∀ y : ι → R, (Finset.univ.filter (fun i => y i ≠ 0)).card = n → ∑ i, y i = 0 →
      ∃ P : Finset (Finset ι), (∀ I ∈ P, CardCondition_22 y I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hcard hsum
  by_cases hNeInProof : ∃ i, y i ≠ 0
  swap
  · push Not at hNeInProof
    exact ⟨∅, by simp, by simp, fun i hi => absurd (hNeInProof i) hi⟩
  obtain ⟨I, hI⟩ := existsUnivFilter_4 y hsum hNeInProof
  have hEquivPerm_2 := hI.1
  have hMemPowerset := hI.2.1
  have hInfinitePlaceBound := hI.2.2.1
  set y' : ι → R := fun i => if i ∈ I then 0 else y i with hy'
  have hsplit : ∀ i, y i = y' i + if i ∈ I then y i else 0 := by
    intro i
    by_cases hi : i ∈ I <;> simp [hy', hi]
  have hsum' : ∑ i, y' i = 0 := by
    have h1 : ∑ i, y i = ∑ i, y' i + ∑ i ∈ I, y i := by
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [h1, hInfinitePlaceBound, add_zero] at hsum
    exact hsum
  have hlt : (Finset.univ.filter (fun i => y' i ≠ 0)).card < n := by
    rw [← hcard]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨j, by simp [hMemPowerset j hj], by simp [hy', hj]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h : i ∈ I
      · simp [hy', h] at hi
      · simpa [hy', h] using hi
  obtain ⟨P', hHsum_3, hHsum_2, hHsum_4⟩ := ih _ hlt y' rfl hsum'
  have hout : ∀ J ∈ P', ∀ j ∈ J, j ∉ I := by
    intro J hJImpl j hj hCardLeCardIdentity
    exact (hHsum_3 J hJImpl).2.1 j hj (by simp [hy', hCardLeCardIdentity])
  have hagreeImpl : ∀ J ∈ P', ∀ j ∈ J, y' j = y j := by
    intro J hJImpl j hj
    simp [hy', hout J hJImpl j hj]
  refine ⟨insert I P', ?_, ?_, ?_⟩
  · intro J hJImpl
    rcases Finset.mem_insert.mp hJImpl with hJImpl | hJImpl
    · rw [hJImpl]
      exact hI
    · exact hcardSumCongr (hagreeImpl J hJImpl) (hHsum_3 J hJImpl)
  · intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with hA | hA <;> rcases Finset.mem_insert.mp hB with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · rw [hA]
      exact Finset.disjoint_left.mpr fun j hCardLeCardIdentity hValuationEqBy_6 => hout B hB j hValuationEqBy_6 hCardLeCardIdentity
    · rw [hB]
      exact Finset.disjoint_left.mpr fun j hMvPolynomialLeMax hCardLeCardIdentity => hout A hA j hMvPolynomialLeMax hCardLeCardIdentity
    · exact hHsum_2 A hA B hB hAB
  · intro i hi
    by_cases hRangeEqMemInsertOfMem : i ∈ I
    · exact ⟨I, Finset.mem_insert_self I P', hRangeEqMemInsertOfMem⟩
    · obtain ⟨J, hJImpl, hIMemRange⟩ := hHsum_4 i (by simp [hy', hRangeEqMemInsertOfMem, hi])
      exact ⟨J, Finset.mem_insert_of_mem hJImpl, hIMemRange⟩

theorem unfoldIMembership_2 : DisjointCondition := by
  unfold DisjointCondition
  intro R _ ι _ _ y hsum
  classical
  exact iMembership_3 _ y rfl hsum

end Arithmetic.Roth.Subspace
