module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum
import P.EffectiveVojtaInequality.ModelProximityRelations.FinrankFinrankPos
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma maximalIdealEqWithZero {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-vAdd v x) := by
  rw [vAdd, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma divAtIffVAdd {x : F} (hx : x ≠ 0) (n : ℕ) : DivAt v x n ↔ (n : ℤ) ≤ vAdd v x := by
  rw [DivAt, maximalIdealEqWithZero v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma vAddIdentity_2 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x * y) = vAdd v x + vAdd v y := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma vAddIdentity_3 (x : F) (k : ℕ) : vAdd v (x ^ k) = k * vAdd v x := by
  simp only [vAdd, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma vAddIdentity_4 (x : F) : vAdd v x⁻¹ = -vAdd v x := by
  simp only [vAdd, map_inv₀, WithZero.log_inv]

private lemma redIff_2 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ vAdd v x = 0 := by
  rw [maximalIdealEqWithZero v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma divAt_2 {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ vAdd v x) : DivAt v x n := by
  by_cases hx : x = 0
  · simp [DivAt, hx]
  · exact (divAtIffVAdd v hx n).2 (h hx)

private lemma vAddNonneg_2 {x : F} (hx : x ≠ 0) (h : DivAt v x 0) : 0 ≤ vAdd v x := by
  simpa using (divAtIffVAdd v hx 0).1 h

private lemma vAddNonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ vAdd v (k : F) := by
  refine vAddNonneg_2 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt] using h

private lemma divAtIffValuation (x : F) : DivAt v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt, Valuation.mem_integer_iff]

private lemma divAt {W : WeierstrassCurve F} (h : IntegralAt v W) :
    DivAt v W.c₄ 0 ∧ DivAt v W.c₆ 0 ∧ DivAt v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [divAtIffValuation] at h₁ h₂ h₃ h₄ h₆
  rw [divAtIffValuation, divAtIffValuation, divAtIffValuation]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma vAddNonneg_3 : 0 ≤ vAdd v (1728 : F) ∧ vAdd v (1728 : F) ≤ 6 * vAdd v (6 : F) := by
  have memComplSingletonIff_3 := vAddNonneg v 27 (by norm_num)
  have h1728 := vAddNonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (vAdd v) h
  rw [vAddIdentity_2 v (by norm_num) (by norm_num), vAddIdentity_3] at h'
  push_cast at memComplSingletonIff_3 h1728 h'
  constructor <;> omega

private lemma flatLeCard (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have hValueNeZero_16 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hOneStrictBound_5 : vAdd v ϖ = 1 := by simp [vAdd, hϖ]
  set N : ℕ := (vAdd v W.a₁).natAbs + (vAdd v W.a₂).natAbs + (vAdd v W.a₃).natAbs +
    (vAdd v W.a₄).natAbs + (vAdd v W.a₆).natAbs
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ hValueNeZero_16
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ vAdd v y → DivAt v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt, hy0]
    rw [divAtIffVAdd v (mul_ne_zero (pow_ne_zero _ hc) hy0), vAddIdentity_2 v (pow_ne_zero _ hc) hy0,
      vAddIdentity_3, vAddIdentity_3, hOneStrictBound_5]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have hCuImpl : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
  refine ⟨(vAdd v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [WeierstrassCurve.variableChange_a₁, hCuImpl, C] using key 1 W.a₁ le_rfl (by omega)
    · simpa [WeierstrassCurve.variableChange_a₂, hCuImpl, C] using key 2 W.a₂ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₃, hCuImpl, C] using key 3 W.a₃ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₄, hCuImpl, C] using key 4 W.a₄ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₆, hCuImpl, C] using key 6 W.a₆ (by norm_num) (by omega)
  · have hValueNeZero_15 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [divAtIffVAdd v hValueNeZero_15]
    omega

private lemma vAddEqMinDiscOrd {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) (hW' : IsModelAt v W W') (hminImpl : ¬ DivAt v W'.Δ (minDiscOrd v W + 1)) :
    0 ≤ vAdd_2 v W ∧ 0 ≤ vAdd_3 v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hValueNeZero_15 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have hMaxIdentity_2 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have hValuationEqBy_8 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) hValueNeZero_19
  obtain ⟨i₄, i₆, hDivAt⟩ := divAt v hint
  have hVariableChangeA := vAddNonneg_2 v hMaxIdentity_2 i₄
  have hVariableChangeA_3 := vAddNonneg_2 v hValuationEqBy_8 i₆
  have hVariableChangeA_2 := vAddNonneg_2 v hValueNeZero_15 hDivAt
  have hle : vAdd v (C • W).Δ ≤ minDiscOrd v W := by
    rw [divAtIffVAdd v hValueNeZero_15] at hminImpl
    push_cast at hminImpl
    omega
  have hgeImpl : (minDiscOrd v W : ℤ) ≤ vAdd v (C • W).Δ := by
    have hmem : (vAdd v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [divAtIffVAdd v hValueNeZero_15]
      omega
    have := Nat.sInf_le hmem
    rw [← minDiscOrd] at this
    omega
  have hEvalEqAeval := congrArg (vAdd v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (vAdd v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (vAdd v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [vAddIdentity_2 v (pow_ne_zero _ hu) hΔ, vAddIdentity_3] at hEvalEqAeval
  rw [vAddIdentity_2 v (pow_ne_zero _ hu) hc₄, vAddIdentity_3] at e₄
  rw [vAddIdentity_2 v (pow_ne_zero _ hu) hValueNeZero_19, vAddIdentity_3] at e₆
  push_cast at hEvalEqAeval e₄ e₆
  have hs : vAddMinDiscOrd v W = -vAdd v ((C.u : F))⁻¹ := by
    unfold vAddMinDiscOrd
    omega
  simp only [vAdd_2, vAdd_3, hs]
  exact ⟨by omega, by omega⟩

private lemma valueNonneg_167 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) : 0 ≤ minVAdd_2 v W := by
  obtain ⟨W₀, monicInProof_36, hminImpl⟩ : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) :=
    Nat.sInf_mem (flatLeCard v W hΔ)
  obtain ⟨ha0, hb0Impl⟩ := vAddEqMinDiscOrd v hΔ hc₄ hValueNeZero_19 monicInProof_36 hminImpl
  obtain ⟨analyticAtInProof, -⟩ := vAddNonneg_3 v
  unfold minVAdd_2
  omega

private lemma jInvIdentity_8 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    jInv W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ ∧
      jInv W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨by rw [jInv]; ring, ?_⟩
  rw [jInv]
  field_simp
  linear_combination -W.c_relation

private lemma jInvDistinct_2 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) : jInv W / 1728 ≠ 0 ∧ jInv W / 1728 - 1 ≠ 0 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := jInvIdentity_8 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  · rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hValueNeZero_19) (inv_ne_zero hΔ)) (inv_ne_zero h1728)

private lemma vAddIdentity_21 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) :
    vAdd v (jInv W / 1728) = 3 * vAdd v W.c₄ - vAdd v W.Δ - vAdd v (1728 : F) ∧
      vAdd v (jInv W / 1728 - 1) = 2 * vAdd v W.c₆ - vAdd v W.Δ - vAdd v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := jInvIdentity_8 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx, vAddIdentity_2 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      vAddIdentity_2 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), vAddIdentity_3, vAddIdentity_4, vAddIdentity_4]
    push_cast
    ring
  · rw [hx1, vAddIdentity_2 v (mul_ne_zero (pow_ne_zero _ hValueNeZero_19) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      vAddIdentity_2 v (pow_ne_zero _ hValueNeZero_19) (inv_ne_zero hΔ), vAddIdentity_3, vAddIdentity_4, vAddIdentity_4]
    push_cast
    ring

private lemma minDiscOrdEqCondExp_2 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0)
    (hvImpl : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], x ≠ 0 → vAdd v x = 0) :
    minDiscOrd v W = 0 ∧ condExp v W = 0 ∧ vAdd_2 v W = 0 ∧ vAdd_3 v W = 0 ∧
      minVAdd_2 v W = 0 ∧ vAdd v (6 : F) = 0 ∧ v.valuation F (jInv W / 1728) = 1 ∧
      v.valuation F (jInv W / 1728 - 1) = 1 := by
  have hint : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], DivAt v x 0 :=
    fun x hx => divAt_2 v 0 fun h0 => by rw [hvImpl x hx h0]; simp
  have hW : IsModelAt v W W :=
    ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp), hint _ (by simp), hint _ (by simp),
      hint _ (by simp), hint _ (by simp)⟩
  have hVariableChangeA_2 := hvImpl _ (by simp) hΔ
  have hVariableChangeA := hvImpl _ (by simp) hc₄
  have hVariableChangeA_3 := hvImpl _ (by simp) hValueNeZero_19
  have powDivisibility_2 := hvImpl _ (by simp) (by norm_num : (6 : F) ≠ 0)
  have hminImpl : minDiscOrd v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨W, hW, ?_⟩)
    rw [divAtIffVAdd v hΔ, hVariableChangeA_2]
    norm_num
  obtain ⟨analyticAtInProof, addLePow_2⟩ := vAddNonneg_3 v
  have hs : vAddMinDiscOrd v W = 0 := by simp [vAddMinDiscOrd, hVariableChangeA_2, hminImpl]
  obtain ⟨hx0, hPowLeS_5⟩ := jInvDistinct_2 hΔ hc₄ hValueNeZero_19
  obtain ⟨hSubringIdentity_2, hVAddIdentity_2⟩ := vAddIdentity_21 v hΔ hc₄ hValueNeZero_19
  refine ⟨hminImpl, by simp [condExp, hminImpl], by simp [vAdd_2, hVariableChangeA, hs],
    by simp [vAdd_3, hVariableChangeA_3, hs], ?_, powDivisibility_2, ?_, ?_⟩
  · simp only [minVAdd_2, vAdd_2, vAdd_3, hVariableChangeA, hVariableChangeA_3, hs, hminImpl]
    omega
  · rw [redIff_2 v hx0, hSubringIdentity_2]
    omega
  · rw [redIff_2 v hPowLeS_5, hVAddIdentity_2]
    omega

end Local

section Sums

variable {F : Type} [Field F] [NumberField F]

private lemma withZeroIdentity_3 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma logEqVAdd_2 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
  have hvImpl : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvImpl, NNReal.coe_zpow,
    Real.log_zpow, withZeroIdentity_3 hvImpl, vAdd]
  push_cast
  ring

private lemma mulSupportIdentity {x : F} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v x‖ =
        |(Algebra.norm ℚ x : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖) =
      (fun w : FinitePlace F => w x) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v x).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w x)
    rw [FinitePlace.prod_eq_inv_abs_norm hx] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma supportEqLog_6 {x : F} (hx : x ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        log |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨hfin, hprodImpl⟩ := mulSupportIdentity hx
  have hfunImpl : (fun v : HeightOneSpectrum (𝓞 F) =>
      (vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) =
      fun v => -log ‖FinitePlace.embedding v x‖ := by
    funext v
    rw [logEqVAdd_2 v hx, neg_neg]
  rw [hfunImpl]
  refine ⟨hfin.subset fun v hvImpl => ?_, ?_⟩
  · intro h1
    apply hvImpl
    simp [show ‖FinitePlace.embedding v x‖ = 1 from h1]
  · rw [finsum_neg_distrib,
      ← Real.log_finprod fun v => norm_pos_iff.mpr ((map_ne_zero _).mpr hx), hprodImpl, Real.log_inv,
      neg_neg]

private lemma supportEqFinrank (n : ℕ) (hn : n ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (vAdd v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        finrank ℚ F * log n := by
  have hx : (n : F) ≠ 0 := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := supportEqLog_6 hx
  refine ⟨h1, ?_⟩
  rw [h2]
  have hN : Algebra.norm ℚ (n : F) = (n : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
  rw [hN]
  push_cast
  rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _), Real.log_pow]

private lemma heightOneSpectrumNeVAdd (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | x ≠ 0 ∧ vAdd v x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine (supportEqLog_6 hx).1.subset fun v hvImpl => ?_
    simp only [Function.mem_support]
    exact mul_ne_zero (by exact_mod_cast hvImpl.2)
      (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'

private lemma heightOneSpectrumNeVAdd_2 (l : List F) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ x ∈ l, x ≠ 0 ∧ vAdd v x ≠ 0}.Finite := by
  refine ((List.finite_toSet l).biUnion fun x _ => heightOneSpectrumNeVAdd x).subset ?_
  rintro v ⟨x, hx, h⟩
  exact Set.mem_biUnion hx h

omit [NumberField F] in
private lemma sumIdentity_627 {f : HeightOneSpectrum (𝓞 F) → ℝ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ v ∉ S, f v = 0) :
    ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  finsum_eq_sum_of_support_subset f fun v hvImpl => by
    by_contra hS
    exact hvImpl (h v hS)

open scoped Classical in
private lemma logarithmicRadicalEqHeightOne (x : F) :
    logarithmicRadical x * finrank ℚ F = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [logarithmicRadical, div_mul_cancel₀ _ hd]
  congr 1
  funext v
  exact finsum_eq_if

private lemma logarithmicRadicalLeLog_2 : logarithmicRadical (-1 : F) ≤ log 2 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hfin, hsum⟩ := supportEqFinrank (F := F) 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hfin hsum
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hptImpl : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
        (vAdd v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ∧
      ((if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≠ 0 →
        (vAdd v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0) := by
    intro v
    have hL : 0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    have powBoundInProof := vAddNonneg v 2 (by norm_num)
    simp only [Nat.cast_ofNat] at powBoundInProof
    have hm : (-1 - 1 : F) = -2 := by norm_num
    have hiff : (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1) ↔
        vAdd v (2 : F) ≠ 0 := by
      rw [hm, Valuation.map_neg, Valuation.map_neg, map_one]
      simp only [ne_eq, not_true_eq_false, false_or, redIff_2 v h2]
    simp only [hiff]
    split_ifs with hc
    · have : (1 : ℝ) ≤ vAdd v (2 : F) := by exact_mod_cast (by omega : (1 : ℤ) ≤ _)
      exact ⟨by nlinarith, fun _ => mul_ne_zero (by positivity) hL.ne'⟩
    · exact ⟨mul_nonneg (by exact_mod_cast powBoundInProof) hL.le, fun h => absurd rfl h⟩
  have hle := finsum_le_finsum (hfin.subset fun v hvImpl => (hptImpl v).2 hvImpl) hfin fun v => (hptImpl v).1
  rw [hsum, ← logarithmicRadicalEqHeightOne] at hle
  rw [mul_comm (finrank ℚ F : ℝ)] at hle
  exact le_of_mul_le_mul_right hle hd

private lemma logarithmicRadicalLeHeightOne (locInProof_62 : NumberFieldHeightOneSpectrum_5) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0) (hValueNeZero_19 : W.c₆ ≠ 0) :
    logarithmicRadical (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        logTameCond W + 4 * log 6 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set S := (heightOneSpectrumNeVAdd_2
    [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)]).toFinset with hS
  have hout : ∀ v ∉ S, ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)],
      x ≠ 0 → vAdd v x = 0 := by
    intro v hvImpl x hx h0
    rw [hS, Set.Finite.mem_toFinset] at hvImpl
    by_contra h
    exact hvImpl ⟨x, hx, h0, h⟩
  have z := fun v hvImpl => minDiscOrdEqCondExp_2 v hΔ hc₄ hValueNeZero_19 (hout v hvImpl)
  have e6 : ((6 : ℕ) : F) = 6 := by norm_num
  have synthInstanceCheckSynthOrder := (supportEqFinrank (F := F) 6 (by norm_num)).2
  rw [e6] at synthInstanceCheckSynthOrder
  rw [sumIdentity_627 S fun v hvImpl => by simp [(z v hvImpl).2.2.2.2.2.1]] at synthInstanceCheckSynthOrder
  have mvPolynomialBound_2 := logarithmicRadicalEqHeightOne (jInv W / 1728)
  rw [sumIdentity_627 S fun v hvImpl => by simp [(z v hvImpl).2.2.2.2.2.2]] at mvPolynomialBound_2
  rw [sumIdentity_627 S fun v hvImpl => by simp [(z v hvImpl).2.2.2.2.1],
    sumIdentity_627 S fun v hvImpl => by simp [(z v hvImpl).2.2.1],
    sumIdentity_627 S fun v hvImpl => by simp [(z v hvImpl).2.2.2.1], logTameCond,
    sumIdentity_627 S fun v hvImpl => by simp [(z v hvImpl).2.1]]
  have hptImpl : ∀ v ∈ S,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        4 * ((vAdd v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
    intro v _
    have hL : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    have h := locInProof_62 F v W hΔ hc₄ hValueNeZero_19
    split_ifs at h ⊢ with hc
    · have h' : (minVAdd_2 v W : ℝ) + 1 ≤
          vAdd_2 v W + vAdd_3 v W + (condExp v W : ℝ) + 4 * vAdd v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (minVAdd_2 v W : ℝ) + 0 ≤
          vAdd_2 v W + vAdd_3 v W + (condExp v W : ℝ) + 4 * vAdd v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum hptImpl
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← mvPolynomialBound_2, synthInstanceCheckSynthOrder] at hsum
  refine le_of_mul_le_mul_right ?_ hd
  simp only [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma heightOneSpectrumNonneg (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) :
    0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F :=
  div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast valueNonneg_167 v hΔ hc₄ hValueNeZero_19)
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

end Sums

section HyperbolicUniformPointsCondition

variable {F : Type} [Field F] [NumberField F]

private lemma logBound_377 : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Arithmetic.V.FinitePlaceCoreTheory.heightLeFinrank_2 F 1728 (by norm_num)
  push_cast at h
  rw [ht, div_le_iff₀ hd]
  linarith

private lemma jInvBound (W : WeierstrassCurve F) :
    ht (jInv W) - log 1728 ≤ ht (jInv W / 1728) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hj : jInv W = jInv W / 1728 * 1728 := (div_mul_cancel₀ _ (by norm_num)).symm
  have h := Height.logHeight₁_mul_le (jInv W / 1728) (1728 : F)
  rw [← hj] at h
  have h1728 := logBound_377 (F := F)
  simp only [ht] at h1728 ⊢
  rw [div_le_iff₀ hd] at h1728
  rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end HyperbolicUniformPointsCondition

private lemma logBound_683 : log 2 + 8 * log 6 ≤ 16 := by
  have h : log 2 + 8 * log 6 = log (2 * 6 ^ 8) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h, Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hp : (2.7 : ℝ) ^ 16 ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith

theorem logTameCondDivNonneg : SharpInequalityAtCondition_2 := by
  intro d ε C hε hLtInProof_11 isIntegralInProof_181 locInProof_62 hZP disjointInProof_22 F _ _ hd W hΔ
  have hT : 0 ≤ logTameCond W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have hOneBound_36 := logBound_683
  have hl2Impl : 0 < log 2 := Real.log_pos one_lt_two
  have hLogEqLogNonneg : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hLogEqLogNonneg_143 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have hAddIdentity_27 : (0 : ℝ) ≤ 1 + ε := by linarith
  have hMulIdentity_229 : (0 : ℝ) ≤ (1 - 5 * ε) / 6 := by linarith
  have hC : 0 ≤ (1 + ε) * (log 2 + log |(discr F : ℝ)| / d) + C := by
    have h := isIntegralInProof_181 F hd (-1) (by norm_num) (by norm_num)
    rw [show ht (-1 : F) = 0 by simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]] at h
    have hn := logarithmicRadicalLeLog_2 (F := F)
    nlinarith [mul_le_mul_of_nonneg_left hn hAddIdentity_27]
  by_cases hspImpl : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := disjointInProof_22 F W hΔ hspImpl
    have hj : ht (jInv W) - log 1728 ≤ 0 := by
      rcases hspImpl with h4 | h6Impl
      · have : jInv W = 0 := by simp [jInv, h4]
        rw [this, ht, Height.logHeight₁_zero, zero_div]
        linarith [Real.log_nonneg   (by norm_num : (1 : ℝ) ≤ 1728)]
      · have : jInv W = 1728 := by
          rw [jInv, div_eq_iff hΔ]
          linear_combination -W.c_relation + (W.c₆ + 0) * h6Impl + 0 * h6Impl
        rw [this]
        linarith [logBound_377 (F := F)]
    have hmax : max (logMinDisc W) (ht (jInv W) - log 1728) ≤ 5 * logTameCond W + 12 * log 6 :=
      max_le hS (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hmax hMulIdentity_229
    nlinarith [mul_nonneg hε.le hT, mul_nonneg hε.le hLogEqLogNonneg_143, mul_nonneg hε.le hl2Impl.le]
  · obtain ⟨hc₄, hValueNeZero_19⟩ := not_or.mp hspImpl
    obtain ⟨hx0, hPowLeS_5⟩ := jInvDistinct_2 hΔ hc₄ hValueNeZero_19
    have hA := isIntegralInProof_181 F hd (jInv W / 1728) hx0 (sub_ne_zero.mp hPowLeS_5)
    obtain ⟨hZ1, hZ2, hPowEqLeTrans_7⟩ := hZP F W hΔ hc₄ hValueNeZero_19
    have hS := logarithmicRadicalLeHeightOne locInProof_62 W hΔ hc₄ hValueNeZero_19
    have hG := heightOneSpectrumNonneg W hΔ hc₄ hValueNeZero_19
    have hj := jInvBound W
    set G := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set A := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set B := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set H := ht (jInv W / 1728) + G
    have h1 : H ≤ (1 + ε) * (A + B + logTameCond W + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_nonneg hε.le hG, mul_le_mul_of_nonneg_left hS hAddIdentity_27]
    have hAB : A + B ≤ 5 * H / 6 + log 2 / 2 := by linarith
    have h2 : (1 - 5 * ε) / 6 * H ≤
        (1 + ε) * (logTameCond W + log 2 / 2 + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_le_mul_of_nonneg_left hAB hAddIdentity_27]
    have hmax : max (logMinDisc W) (ht (jInv W) - log 1728) ≤ H := max_le hZ1 (by linarith)
    have hk : log 2 / 2 + 4 * log 6 ≤ 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmax hMulIdentity_229, mul_le_mul_of_nonneg_left hk hAddIdentity_27]

end Corollaries
