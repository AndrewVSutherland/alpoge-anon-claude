import P.BombieriLangHeights.SearchProcedures.Transfer

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition

open MvPolynomial V.SchemeSetting V.EffectiveForm Module AbcStatement

theorem polynomialNeZero_10 (hL : SearchProcedureMvPolynomialCondition) {K : Type} [CommRing K] (Q : SearchProcedure) (a : K) (y : ℕ → K)
    (h1 : (Q.tendstoBound 0).val (logGtRec a y) ≠ 0) : Q.val (logGtRec Polynomial.X fun i => Polynomial.C (y i)) ≠ 0 := by
  intro hq
  let w : ℕ → Polynomial K := logGtRec Polynomial.X fun i => Polynomial.C (y i)
  change Q.val w = 0 at hq
  have hw : ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) ∘ w = logGtRec a y := by
    funext i
    cases i <;> simp [w]
  have hd := tendstoBoundIdentity hL (Polynomial.derivative' (R := K)) w {0} ?_ Q
  · rw [hq, map_zero, Finset.sum_singleton] at hd
    have h2 : (Q.tendstoBound 0).val w = 0 := by simpa [w] using hd.symm
    have h3 := unfoldSearchProcedureGt ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) w (Q.tendstoBound 0)
    rw [h2, hw, map_zero] at h3
    exact h1 h3.symm
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i => simp [w]

theorem isPrimeNeTop (P : Pair) (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) {y : P.K}
    (h : y ∈ P.chart b) : P.ChartAsIdealCondition b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simpa using h⟩

variable {c : SpacePtsConditionCondition} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (hvImpl : c.IsAdmissibleImpl N T η) (hT : ∀ i ∈ T, i < N)

include hvImpl in
theorem len_eqImpl : c.2.1.length - 1 + 1 = c.2.1.length := by
  have := valuePos_39 hvImpl
  omega

abbrev evalEqZero (δ : Basis (Fin T.length) (detIdentity_2 c N T η) (Derivation ℚ (detIdentity_2 c N T η) (detIdentity_2 c N T η))) : Pair where
  K := detIdentity_2 c N T η
  M := c.2.1.length - 1
  x j := isTranscendenceBasisEqTrdeg c N T η j
  x_zero := by
    show isTranscendenceBasisEqTrdeg c N T η ((0 : Fin _) : ℕ) = 1
    rw [Fin.val_zero]
    exact Subtype.ext hvImpl.2.1
  x_ne b h := (hvImpl.2.2.2.1 b (by have := b.2; have := valuePos_39 hvImpl; omega)).1 (congrArg Subtype.val h)
  hIntermediateFieldEqTop := intermediateFieldEqTop_27 c N T η (len_eqImpl hvImpl)
  n := T.length
  aevalEqPolynomial := δ
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

variable (δ : Basis (Fin T.length) (detIdentity_2 c N T η) (Derivation ℚ (detIdentity_2 c N T η) (detIdentity_2 c N T η)))
  (hδ : ∀ l a, δ l (arithmeticSchemeSetting hvImpl hT a) = if l = a then 1 else 0)

theorem chartMembership_14 (b : Fin ((evalEqZero hvImpl δ).M + 1)) (j : ℕ) :
    isTranscendenceBasisEqTrdeg c N T η j / isTranscendenceBasisEqTrdeg c N T η b ∈ (evalEqZero hvImpl δ).chart b := by
  by_cases h : j < (evalEqZero hvImpl δ).M + 1
  · exact Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩
  · rw [valueEqZero_273 c N T η (by have := valuePos_39 hvImpl; have h2 : ¬ j < c.2.1.length - 1 + 1 := h; omega), zero_div]
    exact zero_mem _

include hδ in
theorem detIdentity_53 (hL : SearchProcedureMvPolynomialCondition) (hLF : PairMatrixCondition) {i : ℕ} (hi : i < T.length + 1) :
    (evalEqZero hvImpl δ).AevalConditionMatrixDetCondition c.2.2.2.1 0 (detIdentity_14 c N T η i) := by
  apply hLF
  intro b q
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := valuePos_39 hvImpl
    omega
  refine ⟨_, fun a => ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : detIdentity_2 c N T η)⁻¹ *
      (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => isTranscendenceBasisEqTrdeg c N T η j / isTranscendenceBasisEqTrdeg c N T η b),
    fun a k l => isTranscendenceBasisEqTrdeg c N T η (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD l 0) /
      isTranscendenceBasisEqTrdeg c N T η b, fun a => isPrimeNeTop _ _ _ ?_, fun a k l => isPrimeNeTop _ _ _ ?_,
    detIdentityEqGetD hvImpl hT δ hδ hL hi hb⟩
  · refine mul_mem ?_ (aevalAevalMemGen _ _ (fun j => chartMembership_14 hvImpl δ b j) _)
    have e : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : detIdentity_2 c N T η)⁻¹ =
        algebraMap ℚ (detIdentity_2 c N T η) ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℚ) + 1)⁻¹ := by
      simp
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  · exact chartMembership_14 hvImpl δ b _

end Arithmetic.SearchHeights.GetDCondition

