import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

namespace UpdateColSelfUpdateColNeTheory

open Filter

variable {K : Type} [Field K] {A : Subfield K}

theorem algGtUpdateCol_2 {r : ℕ} (M : ∀ τ : IsCompactContDiffCondition K, Matrix (Fin r) (Fin r) τ.k)
    (p : ∀ τ : IsCompactContDiffCondition K, Fin r → τ.k) (c : Fin r) (hM : ∀ i j, AlgImpl A fun τ => M τ i j)
    (hp : ∀ i, AlgImpl A fun τ => p τ i) (i j : Fin r) :
    AlgImpl A fun τ => (M τ).updateCol c (p τ) i j := by
  by_cases h : j = c
  · subst h
    simpa [Matrix.updateCol_self] using hp i
  · simpa [Matrix.updateCol_ne h] using hM i j

variable (hA : AlgGenAtomSpanData A) (hm : GenAtomAlgSpanData A) {J : Type} [Fintype J] {r : ℕ}
  (M : ∀ τ : IsCompactContDiffCondition K, Matrix (Fin r) J τ.k) (ω : IsCompactContDiffCondition K → J → ℝ)
  (hM : ∀ i j, AlgImpl A fun τ => M τ i j) (hω : ∀ j, ProjectiveVarietiesCondition A fun τ => ω τ j)
include hA hm hM hω

theorem submatrixDetGt : ProjectiveVarietiesCondition A fun τ => submatrixDet τ.v (M τ) (ω τ) :=
  hm.sup (Fin r → J) (fun σ τ => τ.v ((M τ).submatrix id σ).det * ∏ j, ω τ (σ j)) fun σ =>
    hm.mul _ _ (hm.atom _ (hA.det r (fun τ => (M τ).submatrix id σ) fun i j => hM i (σ j)))
      (hm.prod (Fin r) Finset.univ (fun j τ => ω τ (σ j)) fun j _ => hω (σ j))

omit hA in
theorem topGt_8 : ProjectiveVarietiesCondition A fun τ => top τ.v (M τ) (ω τ) :=
  hm.sup (Fin r × J) (fun q τ => τ.v (M τ q.1 q.2) * ω τ q.2) fun q =>
    hm.mul _ _ (hm.atom _ (hM q.1 q.2)) (hω q.2)

theorem maxTopGt : ProjectiveVarietiesCondition A fun τ => maxTop τ.v (M τ) (ω τ) :=
  hm.mul _ _ (hm.pow _ r (hm.max _ _ hm.one (topGt_8 hm M ω hM hω)))
    (hm.max _ _ hm.one (hm.inv _ (submatrixDetGt hA hm M ω hM hω)))

theorem idealMembershipGt (p : ∀ τ : IsCompactContDiffCondition K, Fin r → τ.k) (hp : ∀ i, AlgImpl A fun τ => p τ i) :
    ProjectiveVarietiesCondition A fun τ => idealMembership_2 τ.v (M τ) (ω τ) (p τ) := by
  have hs : ProjectiveVarietiesCondition A fun τ => ⨆ x : (Fin r → J) × Fin r,
      τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j) :=
    hm.sup ((Fin r → J) × Fin r) (fun x τ => τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j)) fun x =>
      hm.mul _ _ (hm.atom _ (hA.det r _ (algGtUpdateCol_2 (fun τ => (M τ).submatrix id x.1) p x.2
          (fun i j => hM i (x.1 j)) hp)))
        (hm.prod (Fin r) _ (fun j τ => ω τ (x.1 j)) fun j _ => hω (x.1 j))
  exact hm.congr _ _ (hm.mul _ _ hs (hm.inv _ (submatrixDetGt hA hm M ω hM hω)))
    (Eventually.of_forall fun τ => (div_eq_mul_inv _ _).symm)

end UpdateColSelfUpdateColNeTheory

open UpdateColSelfUpdateColNeTheory in
theorem manySubmatrixManyFin : LamConditionSubConditionCondition := fun hA hm K _ _ _ A _ M ω hM hω =>
  ⟨submatrixDetGt (hA K A) (hm K A) M ω hM hω, maxTopGt (hA K A) (hm K A) M ω hM hω,
    fun p hp => idealMembershipGt (hA K A) (hm K A) M ω hM hω p hp⟩

end Arithmetic.Parshin.SpecialisationHeights
