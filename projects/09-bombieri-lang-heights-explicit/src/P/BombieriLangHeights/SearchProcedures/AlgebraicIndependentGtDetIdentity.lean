import P.BombieriLangHeights.SearchProcedures.MatrixGt

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition

open MvPolynomial V.SchemeSetting Module

theorem sumIdentity_806 {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem rangeEqProd_3 {M : Type} [CommMonoid M] (m : ℕ) (h : ℕ → M) :
    ((List.range m).map h).prod = ∏ k : Fin m, h k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

variable {c : SpacePtsConditionCondition} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (hvImpl : c.IsAdmissibleImpl N T η) (hT : ∀ i ∈ T, i < N)

include hvImpl in
theorem valuePos_39 : 0 < c.2.1.length := by
  by_contra h
  have h1 := hvImpl.2.1
  rw [coordEqZero c N T η (by omega)] at h1
  exact zero_ne_one h1

variable (δ : Basis (Fin T.length) (detIdentity_2 c N T η) (Derivation ℚ (detIdentity_2 c N T η) (detIdentity_2 c N T η)))
  (hδ : ∀ l a, δ l (arithmeticSchemeSetting hvImpl hT a) = if l = a then 1 else 0)

include hδ in
theorem matrixGtIdentity_12 (l : Fin T.length) (k : ℕ) : δ l (matrixGt_3 hvImpl hT k) = if k = l then 1 else 0 := by
  unfold matrixGt_3
  split_ifs with h1 h2 h2
  · rw [hδ]
    simp only [h2, ↓reduceIte]
  · rw [hδ]
    have h3 : ¬ (l : ℕ) = k := fun e => h2 e.symm
    simp [Fin.ext_iff, h3]
  · have := l.2
    omega
  · exact map_zero _

include hδ in
theorem supIdentityEqValuationIdentity (hL : SearchProcedureMvPolynomialCondition) (l : Fin T.length) (j : ℕ) :
    supIdentity c N T η (δ l (isTranscendenceBasisEqTrdeg c N T η j)) = c.valuationIdentity_5 N T η l j := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := hvImpl.2.2.2.1 j hj
    set Q := c.2.2.1.getD j []
    have hQ : Q.val (logGtRec (isTranscendenceBasisEqTrdeg c N T η j) (matrixGt_3 hvImpl hT)) = 0 :=
      injectiveSupIdentity c N T η ((supIdentityIdentity_12 hvImpl hT _ _).trans (hs0.trans (map_zero _).symm))
    have hNeInProof : (Q.tendstoBound 0).val (logGtRec (isTranscendenceBasisEqTrdeg c N T η j) (matrixGt_3 hvImpl hT)) ≠ 0 := fun e =>
      hs1 (by rw [← supIdentityEqCoord, ← supIdentityIdentity_12 hvImpl hT, e, map_zero])
    have h := tendstoBoundIdentity hL (δ l) (logGtRec (isTranscendenceBasisEqTrdeg c N T η j) (matrixGt_3 hvImpl hT)) (Finset.range (T.length + 1)) ?_ Q
    · rw [hQ, map_zero, Finset.sum_range_succ'] at h
      simp only [addIdentity_105, aIdentity_13, matrixGtIdentity_12 hvImpl hT δ hδ, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, l.2, ↓reduceIte] at h
      have e : δ l (isTranscendenceBasisEqTrdeg c N T η j) = 0 - (Q.tendstoBound (l + 1)).val (logGtRec (isTranscendenceBasisEqTrdeg c N T η j) (matrixGt_3 hvImpl hT)) /
          (Q.tendstoBound 0).val (logGtRec (isTranscendenceBasisEqTrdeg c N T η j) (matrixGt_3 hvImpl hT)) := by
        field_simp
        linear_combination (-1 : detIdentity_2 c N T η) * h
      rw [e, map_sub, map_zero, map_div₀, supIdentityIdentity_12, supIdentityIdentity_12]
      rfl
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ k =>
        have hk : T.length ≤ k := by simp at hi; omega
        simp [matrixGt_3, not_lt.2 hk]
  · rw [valueEqZero_273 c N T η (not_lt.1 hj), map_zero, map_zero]
    have h3 : c.2.1.length ≤ j := not_lt.1 hj
    rw [← hvImpl.2.2.1] at h3
    simp [SpacePtsConditionCondition.valuationIdentity_5, List.getElem?_eq_none h3]

include hδ in
theorem evalIdentity_15 (hL : SearchProcedureMvPolynomialCondition) {b : ℕ} (hb : b < c.2.1.length) (I : List ℕ) :
    c.adjugateEqPerm N T η b I = supIdentity c N T η
      (Matrix.of fun a l : Fin T.length => δ l (isTranscendenceBasisEqTrdeg c N T η (I.getD a 0) / isTranscendenceBasisEqTrdeg c N T η b)).det := by
  rw [RingHom.map_det]
  unfold SpacePtsConditionCondition.adjugateEqPerm
  congr 1
  ext a l
  have hb0Impl : c.coordImpl N T η b ≠ 0 := (hvImpl.2.2.2.1 b hb).1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Derivation.leibniz_div, smul_eq_mul,
    map_mul, map_sub, map_pow, map_inv₀, supIdentityEqCoord, supIdentityEqValuationIdentity hvImpl hT δ hδ hL]
  field_simp

include hδ in
theorem detIdentityEqGetD (hL : SearchProcedureMvPolynomialCondition) {i : ℕ} (hi : i < T.length + 1) {b : ℕ} (hb : b < c.2.1.length) :
    detIdentity_14 c N T η i = ∑ a : Fin ((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2.length,
      (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : detIdentity_2 c N T η) + 1)⁻¹ *
        (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => isTranscendenceBasisEqTrdeg c N T η j / isTranscendenceBasisEqTrdeg c N T η b) *
      ∏ k : Fin c.2.2.2.1, (Matrix.of fun a' l : Fin T.length => δ l (isTranscendenceBasisEqTrdeg c N T η
        (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD a' 0) / isTranscendenceBasisEqTrdeg c N T η b)).det := by
  apply injectiveSupIdentity c N T η
  have h7 := hvImpl.2.2.2.2.2.2 i hi b hb
  simp only at h7
  have hNeInProof : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hf := (eq_inv_mul_iff_mul_eq₀ hNeInProof).2 h7
  have hdivImpl : supIdentity c N T η ∘ (fun j => isTranscendenceBasisEqTrdeg c N T η j / isTranscendenceBasisEqTrdeg c N T η b) =
      fun j => c.coordImpl N T η j / c.coordImpl N T η b := by
    funext j
    simp [map_div₀]
  rw [supIdentityIdentity_14, hf, map_sum, sumIdentity_806, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rangeEqProd_3, map_mul, map_mul, map_inv₀, map_add, map_natCast, map_one, map_prod, unfoldSearchProcedureGt, hdivImpl]
  simp only [evalIdentity_15 hvImpl hT δ hδ hL hb, mul_assoc]

include hvImpl hT in
theorem algebraicIndependentGtDetIdentity (hL : SearchProcedureMvPolynomialCondition) (hg : FilterCondition T η) :
    AlgebraicIndependent ℚ fun i : Fin T.length => detIdentity_14 c N T η (i + 1) / detIdentity_14 c N T η 0 := by
  set ρ := fun i : Fin T.length => detIdentity_14 c N T η (i + 1) / detIdentity_14 c N T η 0
  set S := Algebra.adjoin ℚ (Set.range ρ)
  have hb := isTranscendenceBasisInProof_15 hvImpl hT hL hg
  have ht : ∀ l, IsAlgebraic S (arithmeticSchemeSetting hvImpl hT l) := by
    intro l
    obtain ⟨hs0, hs1⟩ := hvImpl.2.2.2.2.2.1 l l.2
    let y : ℕ → detIdentity_2 c N T η := comapEqValuation (List.range T.length) fun i => detIdentity_14 c N T η (i + 1) / detIdentity_14 c N T η 0
    have hy : supIdentity c N T η ∘ y =
        comapEqValuation (List.range T.length) fun i => c.natDegreeIdentity N T η (i + 1) / c.natDegreeIdentity N T η 0 := by
      rw [compApplyGetIdentityEq _ (map_zero _)]
      congr 1
      funext i
      simp [map_div₀, supIdentityIdentity_14]
    have ha : supIdentity c N T η (arithmeticSchemeSetting hvImpl hT l) = comapEqValuation T η l := by
      rw [getIdentity_2 _ _ l.2]
      rfl
    have hvalImpl : ∀ p : SearchProcedure, supIdentity c N T η (p.val (logGtRec (arithmeticSchemeSetting hvImpl hT l) y)) = p.val (logGtRec (comapEqValuation T η l)
        (comapEqValuation (List.range T.length) fun i => c.natDegreeIdentity N T η (i + 1) / c.natDegreeIdentity N T η 0)) := by
      intro p
      rw [unfoldSearchProcedureGt, arithmeticSearchHeightsEq, hy, ha]
    refine isAlgebraicInProof_41 hL S (c.2.2.2.2.2.1.getD l []) _ y (fun i => ?_) ?_ ?_
    · simp only [y, rangeIdentity_15]
      split_ifs with h
      · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
      · exact zero_mem _
    · exact injectiveSupIdentity c N T η ((hvalImpl _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← hvalImpl, h, map_zero]
  have halg : Algebra.IsAlgebraic S (detIdentity_2 c N T η) :=
    ⟨fun x => (hb.isAlgebraic.isAlgebraic x).adjoin_of_forall_isAlgebraic fun z hz => by
      obtain ⟨l, rfl⟩ := hz.1
      exact ht l⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) ρ
    hb.cardinalMk_eq_trdeg.le).1

end Arithmetic.SearchHeights.GetDCondition
