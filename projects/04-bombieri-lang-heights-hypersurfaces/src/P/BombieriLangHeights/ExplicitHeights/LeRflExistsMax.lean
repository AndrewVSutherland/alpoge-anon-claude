module
public import P.BombieriLangHeights.ExplicitHeights.Regular
public import P.BombieriLangHeights.IdealSheafHeights.EquivRefl
public import P.BombieriLangHeights.IdealSheafHeights.ValuationEqChart
public import P.BombieriLangHeights.IdealSheafHeights.MatrixNeZero
public import P.BombieriLangHeights.IdealSheafHeights.MatrixDetMemO

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights
open AbcStatement Arithmetic.ExplicitHeights.PairRegularCondition

private theorem sumIdentity_220 {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K)
    (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_assoc]

private theorem valuationIdentity_178 (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (equivRefl_5 P (equivRefl_3 P.M (e, b, i))) = 1 ∧
      ∀ j, P.aevalEqPolynomial j (equivRefl_5 P (equivRefl_3 P.M (e, b, i))) = P.aevalEqPolynomial j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [equivReflIdentity_6]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [equivReflEqAdd]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem leRflExistsMax : PairRegularCondition := by
  intro P m k N f hf
  obtain ⟨⟨j, hj⟩, differentiableOnEqExp⟩ := hf
  refine ⟨2 * (P.M + 1) ^ 2, le_rfl, equivRefl_5 P, quotOfSizeEquivRefl P, ?_⟩
  intro O b hQ hx
  obtain ⟨q, hq⟩ := aevalEqMvPolynomial P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := matrixNeZero_22 P b
  obtain ⟨σ₀, hValuationGt⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := hValuationGt σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => valuationIdentity_178 P O b (σ₀ i) (hx _)
  let I : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => equivRefl_3 P.M (e i, b, σ₀ i)
  have hu : ∀ i, O.valuation ((equivRefl_5 P ∘ I) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.aevalEqPolynomial j ((equivRefl_5 P ∘ I) i) = P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨I, matrixDetNeZero_2 P O b σ₀ h₀ _ hu hdu, fun i => ?_, fun _ => hu⟩
  obtain ⟨t, c, w, hc, hw, heq⟩ := differentiableOnEqExp i b q
  rw [← div_div, heq, sumIdentity_220]
  refine sum_mem fun a _ =>
    mul_mem (yMemO_2 P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
  have hw' := fun i => valuationEqChart P O b hQ hx q hq hj (hw a l i)
  exact matrixDetMemO P O b hQ hx σ₀ hValuationGt h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
    fun i => (hw' i).2

end Arithmetic.ExplicitHeights
