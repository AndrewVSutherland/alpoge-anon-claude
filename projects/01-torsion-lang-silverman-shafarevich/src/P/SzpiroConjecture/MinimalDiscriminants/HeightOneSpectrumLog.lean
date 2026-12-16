module

public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

namespace Corollaries

open IsDedekindDomain NumberField Real Module WeierstrassCurve

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuationEqWithZero_6 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-vAdd v x) := by
  rw [vAdd, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma divAtIffVAdd_2 {x : F} (hx : x ≠ 0) (n : ℕ) :
    DivAt v x n ↔ (n : ℤ) ≤ vAdd v x := by
  rw [DivAt, valuationEqWithZero_6 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma vAddIdentity_11 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x * y) = vAdd v x + vAdd v y := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma vAddIdentity_17 (x : F) (k : ℕ) : vAdd v (x ^ k) = k * vAdd v x := by
  simp only [vAdd, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma vAddIdentity_32 (x : F) (k : ℤ) : vAdd v (x ^ k) = k * vAdd v x := by
  simp only [vAdd, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private lemma vAddIdentity_33 (x : F) : vAdd v x⁻¹ = -vAdd v x := by
  simp only [vAdd, map_inv₀, WithZero.log_inv]

private lemma vAddIdentity_30 (x : F) : vAdd v (-x) = vAdd v x := by
  simp only [vAdd, Valuation.map_neg]

private lemma vAddNonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ vAdd v (k : F) := by
  have h : v.valuation F (k : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (k : 𝓞 F)
  rw [valuationEqWithZero_6 v hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma vAddNonneg_4 : 0 ≤ vAdd v (6 : F) := by
  simpa using vAddNonneg v 6 (by norm_num)

private lemma vAddBound_7 (k m : ℕ) (h : (k : F) * m = 6 ^ 12) :
    vAdd v (k : F) ≤ 12 * vAdd v (6 : F) := by
  have h6Impl : (6 : F) ^ 12 ≠ 0 := by norm_num
  rw [← h] at h6Impl
  have hk : (k : F) ≠ 0 := left_ne_zero_of_mul h6Impl
  have hm : (m : F) ≠ 0 := right_ne_zero_of_mul h6Impl
  have e := congrArg (vAdd v) h
  rw [vAddIdentity_11 v hk hm, vAddIdentity_17] at e
  have := vAddNonneg v m hm
  push_cast at e
  linarith

private lemma divAtIffValuation_2 (x : F) : DivAt v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt, Valuation.mem_integer_iff]

private lemma divAt_3 {W : WeierstrassCurve F} (h : IntegralAt v W) :
    DivAt v W.c₄ 0 ∧ DivAt v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [divAtIffValuation_2] at h₁ h₂ h₃ h₄ h₆
  rw [divAtIffValuation_2, divAtIffValuation_2]
  let W₀ : WeierstrassCurve (v.valuation F).integer :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.Δ.2⟩

private lemma minDiscOrdLeVAdd {W W' : WeierstrassCurve F} (hW' : IsModelAt v W W')
    (hValueNeZero_15 : W'.Δ ≠ 0) (h0 : 0 ≤ vAdd v W'.Δ) : (minDiscOrd v W : ℤ) ≤ vAdd v W'.Δ := by
  have hmem : (vAdd v W'.Δ).toNat ∈
      {n : ℕ | ∃ W'', IsModelAt v W W'' ∧ ¬ DivAt v W''.Δ (n + 1)} := by
    refine ⟨W', hW', ?_⟩
    rw [divAtIffVAdd_2 v hValueNeZero_15]
    omega
  have := Nat.sInf_le hmem
  rw [← minDiscOrd] at this
  omega

end Local


private lemma variableChange {K : Type*} [Field K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {c : K} (hc : c ≠ 0) :
    let C : VariableChange K := ⟨(Units.mk0 c hc)⁻¹, 0, 0, 0⟩
    (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧ (C • W).a₄ = c ^ 4 * W.a₄ ∧
      (C • W).a₆ = c ^ 6 * W.a₆ ∧ (C • W).Δ = c ^ 12 * W.Δ := by
  intro C
  simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_Δ, h₁, h₂, h₃]

section Model

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma isModelAtNeVAdd (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    ∃ W', IsModelAt v W W' ∧ W'.Δ ≠ 0 ∧ 0 ≤ vAdd v W'.Δ ∧
      vAdd v W'.Δ ≤ 10 + 12 * vAdd v (6 : F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := W.exists_variableChange_isShortNF
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have hValueNeZero_16 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hOneStrictBound_5 : vAdd v ϖ = 1 := by simp [vAdd, hϖ]
  have minimalPeriodInProof : ((C₀.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have weierstrassCurve_32 : (C₀ • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ minimalPeriodInProof) hΔ
  have e₄ : (C₀ • W).c₄ = -48 * (C₀ • W).a₄ := c₄_of_isShortNF (W := C₀ • W)
  have e₆ : (C₀ • W).c₆ = -864 * (C₀ • W).a₆ := c₆_of_isShortNF (W := C₀ • W)
  have hEvalEqAeval : (C₀ • W).Δ = -16 * (4 * (C₀ • W).a₄ ^ 3 + 27 * (C₀ • W).a₆ ^ 2) :=
    Δ_of_isShortNF (W := C₀ • W)
  have f₄ : (C₀ • W).c₄ = ((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄ := variableChange_c₄ W C₀
  have f₆ : (C₀ • W).c₆ = ((C₀.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆ := variableChange_c₆ W C₀
  obtain ⟨h₁, h₂, h₃⟩ := hC₀
  have hc : ∀ m : ℤ, (ϖ ^ m)⁻¹ ≠ 0 := fun m => inv_ne_zero (zpow_ne_zero m hValueNeZero_16)
  have hMvPolynomialIdentity_33 : ∀ m : ℤ, vAdd v (ϖ ^ m)⁻¹ = -m := by
    intro m
    rw [vAddIdentity_33, vAddIdentity_32, hOneStrictBound_5, mul_one]
  have hBaseChangeIdentity_3 : ∀ m : ℤ, IsModelAt v W
      ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) ↔
      IntegralAt v ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) := by
    intro m
    exact ⟨fun h => h.2, fun h => ⟨⟨_, (mul_smul _ _ _).symm⟩, h⟩⟩
  rcases hj with h4 | h6Impl
  · have hHahnSeriesIdentity_3 : (C₀ • W).a₄ = 0 := by
      have : (-48 : F) * (C₀ • W).a₄ = 0 := by rw [← e₄, f₄, h4, mul_zero]
      simpa using this
    have hHahnSeriesIdentity_4 : (C₀ • W).a₆ ≠ 0 := by
      intro h
      apply weierstrassCurve_32
      rw [hEvalEqAeval, hHahnSeriesIdentity_3, h]
      ring
    set m : ℤ := vAdd v (C₀ • W).a₆ / 6
    obtain ⟨s₁, s₂, s₃, s₄, s₆, hVariableChange⟩ := variableChange (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have hMulLeOne_2 : W'.a₆ ≠ 0 := by
      rw [s₆]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) hHahnSeriesIdentity_4
    have powDivisibility_2 : vAdd v W'.a₆ = -6 * m + vAdd v (C₀ • W).a₆ := by
      rw [s₆, vAddIdentity_11 v (pow_ne_zero _ (hc m)) hHahnSeriesIdentity_4, vAddIdentity_17, hMvPolynomialIdentity_33]
      push_cast
      ring
    have hPowIdentity_338 : W'.Δ = -(((432 : ℕ) : F) * W'.a₆ ^ 2) := by
      rw [hVariableChange, s₆, hEvalEqAeval, hHahnSeriesIdentity_3]
      push_cast
      ring
    have hValueNeZero_15 : W'.Δ ≠ 0 := by
      rw [hPowIdentity_338]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hMulLeOne_2))
    have hVariableChangeA_2 : vAdd v W'.Δ = vAdd v ((432 : ℕ) : F) + 2 * vAdd v W'.a₆ := by
      rw [hPowIdentity_338, vAddIdentity_30, vAddIdentity_11 v (by norm_num) (pow_ne_zero _ hMulLeOne_2),
        vAddIdentity_17]
      push_cast
      ring
    have hOfIsShortNF_3 := vAddBound_7 v 432 5038848 (by norm_num)
    have hOfIsShortNF_2 := vAddNonneg v 432 (by norm_num)
    refine ⟨W', (hBaseChangeIdentity_3 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, hValueNeZero_15, by omega, by omega⟩
    · rw [s₁]; simp [DivAt]
    · rw [s₂]; simp [DivAt]
    · rw [s₃]; simp [DivAt]
    · rw [s₄, hHahnSeriesIdentity_3, mul_zero]; simp [DivAt]
    · rw [divAtIffVAdd_2 v hMulLeOne_2]
      omega
  · have hHahnSeriesIdentity_4 : (C₀ • W).a₆ = 0 := by
      have : (-864 : F) * (C₀ • W).a₆ = 0 := by rw [← e₆, f₆, h6Impl, mul_zero]
      simpa using this
    have hHahnSeriesIdentity_3 : (C₀ • W).a₄ ≠ 0 := by
      intro h
      apply weierstrassCurve_32
      rw [hEvalEqAeval, hHahnSeriesIdentity_4, h]
      ring
    set m : ℤ := vAdd v (C₀ • W).a₄ / 4
    obtain ⟨s₁, s₂, s₃, s₄, s₆, hVariableChange⟩ := variableChange (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have h4Impl : W'.a₄ ≠ 0 := by
      rw [s₄]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) hHahnSeriesIdentity_3
    have mulBoundInProof_4 : vAdd v W'.a₄ = -4 * m + vAdd v (C₀ • W).a₄ := by
      rw [s₄, vAddIdentity_11 v (pow_ne_zero _ (hc m)) hHahnSeriesIdentity_3, vAddIdentity_17, hMvPolynomialIdentity_33]
      push_cast
      ring
    have hPowIdentity_338 : W'.Δ = -(((64 : ℕ) : F) * W'.a₄ ^ 3) := by
      rw [hVariableChange, s₄, hEvalEqAeval, hHahnSeriesIdentity_4]
      push_cast
      ring
    have hValueNeZero_15 : W'.Δ ≠ 0 := by
      rw [hPowIdentity_338]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ h4Impl))
    have hVariableChangeA_2 : vAdd v W'.Δ = vAdd v ((64 : ℕ) : F) + 3 * vAdd v W'.a₄ := by
      rw [hPowIdentity_338, vAddIdentity_30, vAddIdentity_11 v (by norm_num) (pow_ne_zero _ h4Impl),
        vAddIdentity_17]
      push_cast
      ring
    have hOfIsShortNF := vAddBound_7 v 64 34012224 (by norm_num)
    have hOfIsShortNF_4 := vAddNonneg v 64 (by norm_num)
    refine ⟨W', (hBaseChangeIdentity_3 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, hValueNeZero_15, by omega, by omega⟩
    · rw [s₁]; simp [DivAt]
    · rw [s₂]; simp [DivAt]
    · rw [s₃]; simp [DivAt]
    · rw [divAtIffVAdd_2 v h4Impl]
      omega
    · rw [s₆, hHahnSeriesIdentity_4, mul_zero]; simp [DivAt]

end Model

section Conductor

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma condExpIdentity_2 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) (h0 : minDiscOrd v W ≠ 0) : condExp v W = 2 := by
  unfold condExp
  split_ifs with h1 h2
  · exact absurd h1 h0
  swap
  · rfl
  exfalso
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hnc⟩ := h2
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rcases hj with h4 | h6Impl
  · apply hnc
    rw [variableChange_c₄, h4, mul_zero]
    simp [DivAt]
  · have hMulLeOne_2 : (C • W).c₆ = 0 := by rw [variableChange_c₆, h6Impl, mul_zero]
    have hValueNeZero_15 : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero     _ hu) hΔ
    have hMaxIdentity_2 : (C • W).c₄ ≠ 0 := by
      intro h
      apply hnc
      rw [h]
      simp [DivAt]
    obtain ⟨i₄, hDivAt⟩ := divAt_3      v hint
    rw [divAtIffVAdd_2 v hMaxIdentity_2] at            i₄ hnc
    rw [divAtIffVAdd_2 v hValueNeZero_15] at            hDivAt
    have rel : (1728 : F) * (C • W).Δ    = (C • W).c₄ ^ 3 := by
      rw [c_relation, hMulLeOne_2]
      ring
    have e := congrArg (vAdd v) rel
    rw [vAddIdentity_11 v (by norm_num)          hValueNeZero_15, vAddIdentity_17] at e
    have hVariableChangeA_4 : 0 ≤ vAdd v (1728 : F) := by
      simpa using vAddNonneg                v 1728 (by norm_num)
    have hle := minDiscOrdLeVAdd v                ⟨⟨C, rfl⟩, hint⟩ hValueNeZero_15 (by simpa using hDivAt)
    push_cast at i₄ hnc hDivAt e
    omega

private lemma minDiscOrdLeCondExp (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    (minDiscOrd v W : ℤ) ≤ 5 * condExp v W + 12 * vAdd v (6 : F) := by
  have h6Impl := vAddNonneg_4 v
  by_cases h0 : minDiscOrd v W = 0
  · rw [h0]
    push_cast
    omega
  · rw [condExpIdentity_2 v W hΔ hj h0]
    obtain ⟨W', hW', hValueNeZero_15, hpos, hle⟩ := isModelAtNeVAdd v W hΔ hj
    have := minDiscOrdLeVAdd v hW' hValueNeZero_15 hpos
    push_cast
    omega

end Conductor

section ProductFormula

variable {F : Type} [Field F] [NumberField F]

private lemma withZeroIdentity_16 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma logEqVAdd_3 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding v x‖ =
      -((vAdd v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
  have hvImpl : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvImpl, NNReal.coe_zpow,
    Real.log_zpow, withZeroIdentity_16 hvImpl, vAdd]
  push_cast
  ring

private lemma heightOneSpectrumEqFinrank :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * Real.log 6 := by
  have h6Impl : (6 : F) ≠ 0 := by norm_num
  have hfunImpl : (fun v : HeightOneSpectrum (𝓞 F) =>
      (vAdd v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) =
      fun v => -Real.log ‖FinitePlace.embedding v (6 : F)‖ := by
    funext v
    rw [logEqVAdd_3 v h6Impl, neg_neg]
  have hprodImpl : ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      |(Algebra.norm ℚ (6 : F) : ℝ)|⁻¹ := by
    have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w (6 : F))
    rw [FinitePlace.prod_eq_inv_abs_norm h6Impl] at h
    push_cast at h
    rw [← h]
    exact finprod_congr fun v => FinitePlace.equivHeightOneSpectrum_symm_apply v (6 : F)
  have hnorm : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hfunImpl, finsum_neg_distrib, ← Real.log_finprod fun v =>
    norm_pos_iff.mpr ((map_ne_zero _).mpr h6Impl), hprodImpl, hnorm, Real.log_inv, neg_neg]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_pow]

end ProductFormula

theorem heightOneSpectrumLog_2 : NumberFieldWeierstrassCurveCondition_10 := by
  intro F _ _ W hΔ hj
  classical
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set n : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (minDiscOrd v W : ℝ) * L v with hn
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (condExp v W : ℝ) * L v with hf
  set o : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (vAdd v (6 : F) : ℝ) * L v with ho
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hL0Impl : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  have rEqZero : ∀ v, 0 ≤ f v := fun v => mul_nonneg (Nat.cast_nonneg _) (hL0Impl v)
  have hONonneg_2 : ∀ v, 0 ≤ o v := fun v =>
    mul_nonneg (Int.cast_nonneg (vAddNonneg_4 v)) (hL0Impl v)
  have hptImpl : ∀ v, n v ≤ 5 * f v + 12 * o v := by
    intro v
    have h := minDiscOrdLeCondExp v W hΔ hj
    have h' : (minDiscOrd v W : ℝ) ≤ 5 * (condExp v W : ℝ) + 12 * (vAdd v (6 : F) : ℝ) := by
      exact_mod_cast h
    simp only [hn, hf, ho]
    nlinarith [hL0Impl v]
  have hO : ∑ᶠ v, o v = finrank ℚ F * Real.log 6 := heightOneSpectrumEqFinrank
  have hLogLePow_17 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have key : ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := by
    by_cases hfin : (Function.support n).Finite
    · have hSupportEqBy_7 : (Function.support o).Finite := by
        by_contra h
        rw [finsum_of_infinite_support h] at hO
        exact (mul_pos hd hLogLePow_17).ne' hO.symm
      have hsub : Function.support f ⊆ Function.support n := by
        intro v hvImpl
        simp only [Function.mem_support, hf, hn, ne_eq, mul_eq_zero, not_or] at hvImpl ⊢
        refine ⟨fun h => hvImpl.1 ?_, hvImpl.2⟩
        have h0 : minDiscOrd v W = 0 := by exact_mod_cast h
        simp [condExp, h0]
      set s := hfin.toFinset ∪ hSupportEqBy_7.toFinset
      have en : ∑ᶠ v, n v = ∑ v ∈ s, n v :=
        finsum_eq_sum_of_support_subset n (by simp [s])
      have efImpl : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
        finsum_eq_sum_of_support_subset f (fun v hvImpl => by simpa [s] using Or.inl (hsub hvImpl))
      have zMod_11 : ∑ᶠ v, o v = ∑ v ∈ s, o v :=
        finsum_eq_sum_of_support_subset o (by simp [s])
      rw [en, efImpl, ← hO, zMod_11, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => hptImpl v
    · rw [finsum_of_infinite_support hfin]
      have := finsum_nonneg rEqZero
      positivity
  unfold logMinDisc logTameCond
  rw [div_le_iff₀ hd]
  calc ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := key
    _ = (5 * ((∑ᶠ v, f v) / finrank ℚ F) + 12 * Real.log 6) * finrank ℚ F := by
      field_simp

end Corollaries
