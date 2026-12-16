import P.BombieriLangHeights.SearchProcedures.LenEq

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition

open MvPolynomial V.SchemeSetting V.EffectiveForm Module AbcStatement

variable {c : SpacePtsConditionCondition} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (hvImpl : c.IsAdmissibleImpl N T η) (hT : ∀ i ∈ T, i < N)
  (δ : Basis (Fin T.length) (detIdentity_2 c N T η) (Derivation ℚ (detIdentity_2 c N T η) (detIdentity_2 c N T η)))
  (hδ : ∀ l a, δ l (arithmeticSchemeSetting hvImpl hT a) = if l = a then 1 else 0)

include hvImpl hT in
theorem aevalEqPolynomial_5 (hg : FilterCondition T η) (l : Fin T.length) :
    ∃ j : Fin ((evalEqZero hvImpl δ).M + 1), isTranscendenceBasisEqTrdeg c N T η j = arithmeticSchemeSetting hvImpl hT l := by
  have hNeInProof : arithmeticSchemeSetting hvImpl hT l ≠ 0 := (algebraicIndependent_11 hvImpl hT hg).ne_zero l
  rcases hvImpl.2.2.2.2.1 (T.get l) (hT _ (List.get_mem _ _)) with h | ⟨j, hj, h⟩
  · exact absurd (Subtype.ext h) hNeInProof
  · refine ⟨⟨j, ?_⟩, Subtype.ext h.symm⟩
    show j < c.2.1.length - 1 + 1
    have := valuePos_39 hvImpl
    omega

variable (T' : Fin T.length → Fin ((evalEqZero hvImpl δ).M + 1)) (hT' : ∀ l, isTranscendenceBasisEqTrdeg c N T η (T' l) = arithmeticSchemeSetting hvImpl hT l)

include hδ hT' in
theorem pairIdentity_4 : (evalEqZero hvImpl δ).matrixDet ((evalEqZero hvImpl δ).x ∘ T') = ∏ l, (arithmeticSchemeSetting hvImpl hT l)⁻¹ := by
  rw [Pair.matrixDet, ← Matrix.det_diagonal]
  congr 1
  ext a l
  simp only [Function.comp_apply, hT', Matrix.of_apply, Matrix.diagonal_apply]
  rw [hδ]
  by_cases h : a = l
  · subst h
    simp
  · simp [h, Ne.symm h]

include hT' in
theorem quotOfSize_29 (hC : PrimcodableComputableVarREPredData) (hB : MvPolynomialBoundedDegreeCondition) (hg : FilterCondition T η) (A B : SearchProcedure) (m : ℕ) {g : ℕ}
    (hA : size A + T.length * m ≤ g) (hBs : size B ≤ g) :
    QuotOfSize g (evalEqZero hvImpl δ).x (A.val (isTranscendenceBasisEqTrdeg c N T η) / B.val (isTranscendenceBasisEqTrdeg c N T η) / (∏ l, (arithmeticSchemeSetting hvImpl hT l)⁻¹) ^ m) := by
  let vA : ℕ → MvPolynomial (Fin ((evalEqZero hvImpl δ).M + 1)) ℤ := fun j =>
    if h : j < (evalEqZero hvImpl δ).M + 1 then X ⟨j, h⟩ else 0
  have algebraMapInProof_153 : ∀ p : SearchProcedure, aeval (evalEqZero hvImpl δ).x (p.val vA) = p.val (isTranscendenceBasisEqTrdeg c N T η) := by
    intro p
    rw [← AlgHom.coe_toRingHom, unfoldSearchProcedureGt]
    congr 1
    funext j
    by_cases h : j < (evalEqZero hvImpl δ).M + 1
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, AlgHom.coe_toRingHom, aeval_X]
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, map_zero]
      have h2 : ¬ j < c.2.1.length - 1 + 1 := h
      have := valuePos_39 hvImpl
      exact (valueEqZero_273 c N T η (by omega)).symm
  have hGetDInProof : ∀ k, vA k = 0 ∨ ∃ t, vA k = X t := fun k => by
    by_cases h : k < (evalEqZero hvImpl δ).M + 1
    · exact Or.inr ⟨⟨k, h⟩, by simp only [vA, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [vA, h, ↓reduceDIte])
  have hNeInProof : ∀ l, arithmeticSchemeSetting hvImpl hT l ≠ 0 := (algebraicIndependent_11 hvImpl hT hg).ne_zero
  by_cases hB0 : B.val (isTranscendenceBasisEqTrdeg c N T η) = 0
  · refine ⟨0, 1, (hB _ (Fin 1) g g 0 0).2.1, boundedDegreeMvPolynomial_2 hB g, by simp, ?_⟩
    simp [hB0]
  · refine ⟨A.val vA * ∏ l, X (T' l) ^ m, B.val vA, ?_, boundedDegree hB hBs (hC.bounded B vA hGetDInProof), ?_, ?_⟩
    · have h3 := boundedDegree_3 hB (hC.bounded A vA hGetDInProof) (boundedDegreeMemMvPolynomial hB Finset.univ T' m)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact boundedDegree hB hA h3
    · rwa [algebraMapInProof_153]
    · rw [map_mul, algebraMapInProof_153, algebraMapInProof_153, map_prod]
      simp only [map_pow, aeval_X, hT']
      rw [Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul, Finset.prod_pow]
      field_simp

include hδ hT' in
theorem quotOfSizeDetIdentity (hC : PrimcodableComputableVarREPredData) (hB : MvPolynomialBoundedDegreeCondition) (hg : FilterCondition T η) {g : ℕ} (i : ℕ)
    (hA : size (c.2.2.2.2.1.getD i ([], [])).1 + T.length * c.2.2.2.1 ≤ g)
    (hBs : size (c.2.2.2.2.1.getD i ([], [])).2 ≤ g) :
    QuotOfSize g (evalEqZero hvImpl δ).x (detIdentity_14 c N T η i / (evalEqZero hvImpl δ).matrixDet ((evalEqZero hvImpl δ).x ∘ T') ^ c.2.2.2.1) := by
  rw [pairIdentity_4 hvImpl hT δ hδ T' hT']
  exact quotOfSize_29 hvImpl hT δ T' hT' hC hB hg _ _ _ hA hBs

include hT' in
theorem algOfSize_50 (hL : SearchProcedureMvPolynomialCondition) (hC : PrimcodableComputableVarREPredData) (hB : MvPolynomialBoundedDegreeCondition) {g : ℕ} (b : Fin ((evalEqZero hvImpl δ).M + 1))
    (hQ : size (c.2.2.1.getD b []) ≤ g) : AlgOfSize g ((evalEqZero hvImpl δ).x ∘ T') ((evalEqZero hvImpl δ).x b) := by
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := valuePos_39 hvImpl
    omega
  obtain ⟨-, hs0, hs1⟩ := hvImpl.2.2.2.1 b hb
  let inrInProof_40 : ℕ → MvPolynomial (Option (Fin T.length)) ℤ :=
    logGtRec (X none) fun k => if h : k < T.length then X (some ⟨k, h⟩) else 0
  have hValuationLtOne_3 : ∀ k, inrInProof_40 k = 0 ∨ ∃ t, inrInProof_40 k = X t := by
    intro k
    cases k with
    | zero => exact Or.inr ⟨none, rfl⟩
    | succ k =>
      by_cases h : k < T.length
      · exact Or.inr ⟨some ⟨k, h⟩, by simp [inrInProof_40, h]⟩
      · exact Or.inl (by simp [inrInProof_40, h])
  let ψ : MvPolynomial (Option (Fin T.length)) ℤ →+* detIdentity_2 c N T η :=
    ((aeval fun o : Option (Fin T.length) => o.elim ((evalEqZero hvImpl δ).x b) ((evalEqZero hvImpl δ).x ∘ T') :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] detIdentity_2 c N T η) : _ →+* _)
  have logHeightLeFinrank : ψ ∘ inrInProof_40 = logGtRec (isTranscendenceBasisEqTrdeg c N T η b) (matrixGt_3 hvImpl hT) := by
    funext k
    cases k with
    | zero => simp [ψ, inrInProof_40]
    | succ k =>
      by_cases h : k < T.length
      · simp [ψ, inrInProof_40, h, matrixGt_3, hT']
      · simp [ψ, inrInProof_40, h, matrixGt_3]
  let φ : MvPolynomial (Option (Fin T.length)) ℤ →+* Polynomial (detIdentity_2 c N T η) :=
    ((aeval fun o : Option (Fin T.length) => o.elim Polynomial.X fun l => Polynomial.C (arithmeticSchemeSetting hvImpl hT l) :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] Polynomial (detIdentity_2 c N T η)) : _ →+* _)
  have hφ : φ ∘ inrInProof_40 = logGtRec Polynomial.X fun k => Polynomial.C (matrixGt_3 hvImpl hT k) := by
    funext k
    cases k with
    | zero => simp [φ, inrInProof_40]
    | succ k =>
      by_cases h : k < T.length
      · simp [φ, inrInProof_40, h, matrixGt_3]
      · simp [φ, inrInProof_40, h, matrixGt_3]
  refine ⟨(c.2.2.1.getD b []).val inrInProof_40, fun h0 => polynomialNeZero_10 hL (c.2.2.1.getD b []) (isTranscendenceBasisEqTrdeg c N T η b) (matrixGt_3 hvImpl hT) ?_ ?_,
    boundedDegree hB hQ (hC.bounded _ inrInProof_40 hValuationLtOne_3), ?_⟩
  · intro e
    apply hs1
    rw [← supIdentityEqCoord, ← supIdentityIdentity_12 hvImpl hT, e, map_zero]
  · have h3 := unfoldSearchProcedureGt φ inrInProof_40 (c.2.2.1.getD b [])
    rw [h0, map_zero, hφ] at h3
    exact h3.symm
  · have h3 := unfoldSearchProcedureGt ψ inrInProof_40 (c.2.2.1.getD b [])
    rw [logHeightLeFinrank] at h3
    exact h3.trans (injectiveSupIdentity c N T η ((supIdentityIdentity_12 hvImpl hT _ _).trans (hs0.trans (map_zero _).symm)))

end Arithmetic.SearchHeights.GetDCondition

