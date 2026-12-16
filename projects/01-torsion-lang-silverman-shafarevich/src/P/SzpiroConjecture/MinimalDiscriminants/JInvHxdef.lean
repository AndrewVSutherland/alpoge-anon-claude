module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module Height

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

private lemma vAddIdentity_15 (x : F) : vAdd v (-x) = vAdd v x := by
  simp only [vAdd, Valuation.map_neg]

private lemma redIff_2 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ vAdd v x = 0 := by
  rw [maximalIdealEqWithZero v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma vAddNonneg_2 {x : F} (hx : x ≠ 0) (h : DivAt v x 0) : 0 ≤ vAdd v x := by
  simpa using (divAtIffVAdd v hx 0).1 h

private lemma vAddNonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ vAdd v (k : F) := by
  refine vAddNonneg_2 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt] using h

private lemma minLeVAdd {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (vAdd v x) (vAdd v y) ≤ vAdd v (x - y) := by
  have h := Valuation.map_sub (v.valuation F) x y
  rw [maximalIdealEqWithZero v hx, maximalIdealEqWithZero v hy, maximalIdealEqWithZero v hxy] at h
  rcases le_max_iff.1 h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega

private lemma flatLeCard (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have hValueNeZero_16 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hOneStrictBound_5 : vAdd v ϖ = 1 := by simp [vAdd, hϖ]
  set N : ℕ := (vAdd v W.a₁).natAbs + (vAdd v W.a₂).natAbs + (vAdd v W.a₃).natAbs +
    (vAdd v W.a₄).natAbs + (vAdd v W.a₆).natAbs with hN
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
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, hCuImpl, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, hCuImpl, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, hCuImpl, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, hCuImpl, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, hCuImpl, C] using this
  · have hValueNeZero_15 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [divAtIffVAdd v hValueNeZero_15]
    omega

private lemma vAddEqMinDiscOrd_2 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    vAdd v W.Δ = minDiscOrd v W + 12 * vAddMinDiscOrd v W := by
  obtain ⟨W', hW', hminImpl⟩ : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) :=
    Nat.sInf_mem (flatLeCard v W hΔ)
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hValueNeZero_15 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have hVariableChangeA_2 : 0 ≤ vAdd v (C • W).Δ := by
    refine vAddNonneg_2 v hValueNeZero_15 ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hint
    have hmem : ∀ y : F, DivAt v y 0 → y ∈ (v.valuation F).integer := fun y h => by
      simpa [DivAt, Valuation.mem_integer_iff] using h
    let W₀ : WeierstrassCurve (v.valuation F).integer :=
      ⟨⟨_, hmem _ h₁⟩, ⟨_, hmem _ h₂⟩, ⟨_, hmem _ h₃⟩, ⟨_, hmem _ h₄⟩, ⟨_, hmem _ h₆⟩⟩
    have hW : W₀.map (v.valuation F).integer.subtype = C • W := by
      ext <;> rfl
    have := W₀.Δ.2
    rw [Valuation.mem_integer_iff] at this
    simpa [DivAt, ← hW, WeierstrassCurve.map_Δ] using this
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
  rw [vAddIdentity_2 v (pow_ne_zero _ hu) hΔ, vAddIdentity_3] at hEvalEqAeval
  push_cast at hEvalEqAeval
  unfold vAddMinDiscOrd
  omega

private lemma vAddNonneg_9 : 0 ≤ vAdd v (1728 : F) := by
  exact_mod_cast vAddNonneg v 1728 (by norm_num)

private lemma vAddIdentity_25 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) :
    vAdd v (jInv W / 1728) = 3 * vAdd v W.c₄ - vAdd v W.Δ - vAdd v (1728 : F) ∧
      vAdd v (jInv W / 1728 - 1) = 2 * vAdd v W.c₆ - vAdd v W.Δ - vAdd v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv]
    ring
  have hx1 : jInv W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv]
    field_simp
    linear_combination -W.c_relation
  constructor
  · rw [hx, vAddIdentity_2 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      vAddIdentity_2 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), vAddIdentity_3, vAddIdentity_4, vAddIdentity_4]
    push_cast
    ring
  · rw [hx1, vAddIdentity_2 v (mul_ne_zero (pow_ne_zero _ hValueNeZero_19) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      vAddIdentity_2 v (pow_ne_zero _ hValueNeZero_19) (inv_ne_zero hΔ), vAddIdentity_3, vAddIdentity_4, vAddIdentity_4]
    push_cast
    ring

private lemma minDiscOrdLeMax {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) :
    (minDiscOrd v W : ℤ) ≤ max 0 (-vAdd v (jInv W / 1728)) + minVAdd_2 v W ∧
      3 * vAdd_2 v W ≤ max 0 (vAdd v (jInv W / 1728)) + minVAdd_2 v W ∧
      2 * vAdd_3 v W ≤ max 0 (vAdd v (jInv W / 1728 - 1)) + minVAdd_2 v W := by
  have hshift := vAddEqMinDiscOrd_2 v hΔ
  have o := vAddNonneg_9 v
  obtain ⟨hSubringIdentity_2, hVAddIdentity_2⟩ := vAddIdentity_25 v hΔ hc₄ hValueNeZero_19
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hk : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero h1728 hΔ
  have e₁ := W.c_relation
  have u₁ := minLeVAdd v (pow_ne_zero 3 hc₄) (pow_ne_zero 2 hValueNeZero_19) (e₁ ▸ hk)
  rw [← e₁, vAddIdentity_2 v h1728 hΔ, vAddIdentity_3, vAddIdentity_3] at u₁
  have e₂ : W.c₄ ^ 3 - 1728 * W.Δ = W.c₆ ^ 2 := by linear_combination -e₁
  have lamSubmodule := minLeVAdd v (pow_ne_zero 3 hc₄) hk (e₂ ▸ pow_ne_zero 2 hValueNeZero_19)
  rw [e₂, vAddIdentity_2 v h1728 hΔ, vAddIdentity_3, vAddIdentity_3] at lamSubmodule
  have e₃ : W.c₆ ^ 2 - -(1728 * W.Δ) = W.c₄ ^ 3 := by linear_combination e₁
  have u₃ := minLeVAdd v (pow_ne_zero 2 hValueNeZero_19) (neg_ne_zero.2 hk)
    (e₃ ▸ pow_ne_zero 3 hc₄)
  rw [e₃, vAddIdentity_15, vAddIdentity_2 v h1728 hΔ, vAddIdentity_3, vAddIdentity_3] at u₃
  unfold minVAdd_2 vAdd_2 vAdd_3
  rw [hSubringIdentity_2, hVAddIdentity_2]
  push_cast at u₁ lamSubmodule u₃ ⊢
  omega

private lemma logNonneg_8 : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma logEqMax_3 {y : F} (hy : y ≠ 0) :
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm v y) =
      ((max 0 (-vAdd v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    maximalIdealEqWithZero v hy, WithZero.exp_eq_coe_ofAdd,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [show ∀ r : ℝ, log⁺ r = max 0 (log r) from fun r => rfl, Real.log_zpow, Int.cast_max,
    Int.cast_zero, max_mul_of_nonneg _ _ (logNonneg_8 v), zero_mul]

end Local

section NumberFieldFinrankCondition_13

variable {F : Type} [Field F] [NumberField F]

private lemma heightOneSpectrumLeLogHeight_5 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (-vAdd v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y) = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-vAdd v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_congr fun v => logEqMax_3 v hy
  linarith

private lemma heightOneSpectrumLeLogHeight_4 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (vAdd v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  have h := heightOneSpectrumLeLogHeight_5 (inv_ne_zero hy)
  simp only [vAddIdentity_4, neg_neg] at h
  rwa [Height.logHeight₁_inv] at h

private lemma heightOneSpectrumDistinct {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  have h : (Function.mulSupport fun w : FinitePlace F => w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
  intro v hvImpl
  simp only [Set.mem_preimage, Function.mem_mulSupport, Set.mem_ofPred_eq] at hvImpl ⊢
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', ne_eq,
    NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
      (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))]
  exact hvImpl

private lemma heightOneSpectrumDivAt (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v y 0}.Finite := by
  by_cases hy : y = 0
  · simp [DivAt, hy]
  refine (heightOneSpectrumDistinct hy).subset fun v hvImpl => ?_
  simp only [Set.mem_ofPred_eq] at hvImpl ⊢
  intro h
  exact hvImpl (by simp [DivAt, h])

private lemma logBound_422 {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    {f g h : HeightOneSpectrum (𝓞 F) → ℤ} (hf : ∀ v ∉ S, f v = 0) (hg : ∀ v ∉ S, g v = 0)
    (hh : ∀ v ∉ S, h v = 0) (hle : ∀ v, f v ≤ g v + h v) :
    ∑ᶠ v, (f v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v, (g v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        ∑ᶠ v, (h v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have fin : ∀ k : HeightOneSpectrum (𝓞 F) → ℤ, (∀ v ∉ S, k v = 0) →
      (Function.support fun v => (k v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite :=
    fun k hk => hS.subset fun v hvImpl => by
      by_contra hvSImpl
      exact hvImpl (by simp [hk v hvSImpl])
  rw [← finsum_add_distrib (fin g hg) (fin h hh)]
  refine finsum_le_finsum (fin f hf) ?_ fun v => ?_
  · refine (fin (g + h) fun v hvImpl => by simp [hg v hvImpl, hh v hvImpl]).subset fun v hvImpl => ?_
    simp only [Function.mem_support, Pi.add_apply, Int.cast_add] at hvImpl ⊢
    rwa [← add_mul] at hvImpl
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [← Int.cast_add]; exact Int.cast_le.2 (hle v))
      (logNonneg_8 v)

end NumberFieldFinrankCondition_13

theorem jInvHxdef : NumberFieldWeierstrassCurveCondition_9 := by
  intro F _ _ W hΔ hc₄ hValueNeZero_19
  set x := jInv W / 1728 with hxdef
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := by
    rw [hxdef, jInv]
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have hPowLeS_5 : x - 1 ≠ 0 := by
    rw [hxdef, jInv, sub_ne_zero]
    intro h
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
    apply hValueNeZero_19
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ¬ DivAt v W.a₁ 0} ∪ {v | ¬ DivAt v W.a₂ 0} ∪ {v | ¬ DivAt v W.a₃ 0} ∪
      {v | ¬ DivAt v W.a₄ 0} ∪ {v | ¬ DivAt v W.a₆ 0} ∪ {v | v.valuation F W.Δ ≠ 1} ∪
      {v | v.valuation F W.c₄ ≠ 1} ∪ {v | v.valuation F W.c₆ ≠ 1} ∪
      {v | v.valuation F (1728 : F) ≠ 1} with hSdef
  have hS : S.Finite := by
    simp only [hSdef]
    exact ((((((((heightOneSpectrumDivAt _).union (heightOneSpectrumDivAt _)).union
      (heightOneSpectrumDivAt _)).union (heightOneSpectrumDivAt _)).union (heightOneSpectrumDivAt _)).union
      (heightOneSpectrumDistinct hΔ)).union (heightOneSpectrumDistinct hc₄)).union
      (heightOneSpectrumDistinct hValueNeZero_19)).union (heightOneSpectrumDistinct h1728)
  have out : ∀ v ∉ S, minDiscOrd v W = 0 ∧ vAdd_2 v W = 0 ∧ vAdd_3 v W = 0 ∧
      minVAdd_2 v W = 0 ∧ vAdd v x = 0 ∧ vAdd v (x - 1) = 0 := by
    intro v hvImpl
    simp only [hSdef, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hvImpl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, hValuationEqWithZero⟩, hVariableChangeA_7⟩, hVariableChangeA_8⟩, hValuationIdentity_17⟩ := hvImpl
    rw [redIff_2 v hΔ] at hValuationEqWithZero
    rw [redIff_2 v hc₄] at hVariableChangeA_7
    rw [redIff_2 v hValueNeZero_19] at hVariableChangeA_8
    rw [redIff_2 v h1728] at hValuationIdentity_17
    have hn : minDiscOrd v W = 0 := by
      refine Nat.le_zero.1 (Nat.sInf_le ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, h₁, h₂, h₃, h₄, h₆⟩, ?_⟩)
      rw [divAtIffVAdd v hΔ]
      omega
    have hs : vAddMinDiscOrd v W = 0 := by
      simp [vAddMinDiscOrd, hn, hValuationEqWithZero]
    obtain ⟨hSubringIdentity_2, hVAddIdentity_2⟩ := vAddIdentity_25 v hΔ hc₄ hValueNeZero_19
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
    · simp [vAdd_2, hs, hVariableChangeA_7]
    · simp [vAdd_3, hs, hVariableChangeA_8]
    · simp [minVAdd_2, vAdd_2, vAdd_3, hs, hVariableChangeA_7, hVariableChangeA_8, hn, hValuationIdentity_17]
    · rw [hSubringIdentity_2]
      omega
    · rw [hVAddIdentity_2]
      omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hH : ht x = logHeight₁ x / finrank ℚ F := rfl
  rw [hH]
  set G := ∑ᶠ v : HeightOneSpectrum (𝓞 F), (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)
  refine ⟨?_, ?_, ?_⟩
  · have key := logBound_422 hS (f := fun v => (minDiscOrd v W : ℤ))
      (g := fun v => max 0 (-vAdd v x)) (h := fun v => minVAdd_2 v W)
      (fun v hvImpl => by simp [(out v hvImpl).1]) (fun v hvImpl => by simp [(out v hvImpl).2.2.2.2.1])
      (fun v hvImpl => (out v hvImpl).2.2.2.1) (fun v => (minDiscOrdLeMax v hΔ hc₄ hValueNeZero_19).1)
    have hp := heightOneSpectrumLeLogHeight_5 (F := F) hx0
    simp only [Int.cast_natCast] at key
    rw [logMinDisc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have key := logBound_422 hS (f := fun v => 3 * vAdd_2 v W)
      (g := fun v => max 0 (vAdd v x)) (h := fun v => minVAdd_2 v W)
      (fun v hvImpl => by simp [(out v hvImpl).2.1]) (fun v hvImpl => by simp [(out v hvImpl).2.2.2.2.1])
      (fun v hvImpl => (out v hvImpl).2.2.2.1) (fun v => (minDiscOrdLeMax v hΔ hc₄ hValueNeZero_19).2.1)
    have hz := heightOneSpectrumLeLogHeight_4 (F := F) hx0
    rw [mul_div_assoc', mul_finsum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    linarith
  · have key := logBound_422 hS (f := fun v => 2 * vAdd_3 v W)
      (g := fun v => max 0 (vAdd v (x - 1))) (h := fun v => minVAdd_2 v W)
      (fun v hvImpl => by simp [(out v hvImpl).2.2.1]) (fun v hvImpl => by simp [(out v hvImpl).2.2.2.2.2])
      (fun v hvImpl => (out v hvImpl).2.2.2.1) (fun v => (minDiscOrdLeMax v hΔ hc₄ hValueNeZero_19).2.2)
    have hz := heightOneSpectrumLeLogHeight_4 (F := F) hPowLeS_5
    have hsub := Height.logHeight₁_sub_le x (1 : F)
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at hsub
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    rw [mul_div_assoc', mul_finsum, ← add_div,
      show log 2 = (finrank ℚ F : ℝ) * log 2 / finrank ℚ F by field_simp, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith

end Corollaries
