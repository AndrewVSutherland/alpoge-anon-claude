module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities
public import P.BombieriLangHeights.IdealSheafHeights.MatrixDetMemO
public import P.BombieriLangHeights.IdealSheafHeights.EquivRefl
public import P.BombieriLangHeights.IdealSheafHeights.ValuationEqChart
public import P.BombieriLangHeights.IdealSheafHeights.MatrixNeZero

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4.TagMatrixIccData
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.ExplicitHeights Arithmetic.ExplicitHeights.PairRegularCondition

theorem sumIdentity_220 {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K) (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]

theorem aevalMemChart_4 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    aeval (fun i => P.x i / P.x b) p ∈ P.chart b := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem _ a
  | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

theorem valuationEqChart_2 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.chart b))
    (hq : ∀ s : P.chart b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) {u : P.K} (hu : P.AevalCondition_8 b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.chart b, O.valuation s = 1 ∧ s * u ∈ P.chart b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  have hle := (O.valuation_le_one_iff _).2 (yMemO_2 P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff _).2 (yMemO_2 P O b hQ hx q hq h2)
  rw [map_mul, map_pow, hj, one_pow, one_mul] at hle hle'
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, hsuImpl⟩ := h1
    refine ⟨s * aeval (fun i => P.x i / P.x b) (P.g j) ^ N,
      mul_mem s.2 (pow_mem (aevalMemChart_4 P b (P.g j)) N), ?_, ?_⟩
    · rw [map_mul, map_pow, hj, one_pow, mul_one, hq s hs]
    · rw [mul_assoc]
      exact hsuImpl

theorem valuationIdentity_190 (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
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

theorem matrixDetDistinct (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = equivRefl_5 P l) {m k N : ℕ} (f : Fin N → P.K) (hf : ∀ i, P.AevalConditionMatrixDetCondition m k (f i))
    (O : ValuationSubring P.K) (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    {j : Fin P.r} (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) :
    ∃ I : Fin P.n → Fin t, P.matrixDet (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.matrixDet (u ∘ I) ^ m) ∈ O) ∧
      ∀ l, O.valuation (u (I l)) = 1 := by
  obtain ⟨q, hq⟩ := aevalEqMvPolynomial P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := matrixNeZero_22 P b
  obtain ⟨σ₀, hValuationGt⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := hValuationGt σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => valuationIdentity_190 P O b (σ₀ i) (hx _)
  let I₀ : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => equivRefl_3 P.M (e i, b, σ₀ i)
  have hI : u ∘ (ι ∘ I₀) = equivRefl_5 P ∘ I₀ := funext fun i => hι (I₀ i)
  have hu : ∀ i, O.valuation ((equivRefl_5 P ∘ I₀) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.aevalEqPolynomial j ((equivRefl_5 P ∘ I₀) i) = P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨ι ∘ I₀, ?_, fun i => ?_, fun l => ?_⟩
  · rw [hI]
    exact matrixDetNeZero_2 P O b σ₀ h₀ _ hu hdu
  · obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
    rw [hI, ← div_div, heq, sumIdentity_220]
    refine sum_mem fun a _ =>
      mul_mem (yMemO_2 P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
    have hw' := fun i => valuationEqChart_2 P O b hQ hx q hq hj (hw a l i)
    exact matrixDetMemO P O b hQ hx σ₀ hValuationGt h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
      fun i => (hw' i).2
  · show O.valuation (u (ι (I₀ l))) = 1
    rw [hι]
    exact hu l

end Arithmetic.CharZeroIntermediateFieldCondition_4.TagMatrixIccData
