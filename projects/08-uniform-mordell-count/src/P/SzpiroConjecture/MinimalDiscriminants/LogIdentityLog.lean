module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section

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

private lemma redIff_2 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ vAdd v x = 0 := by
  rw [maximalIdealEqWithZero v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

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

private lemma vAddEqMinDiscOrd {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hValueNeZero_19 : W.c₆ ≠ 0) (hW' : IsModelAt v W W') (hminImpl : ¬ DivAt v W'.Δ (minDiscOrd v W + 1)) :
    vAdd v W.Δ = minDiscOrd v W + 12 * vAddMinDiscOrd v W ∧
      vAdd v W'.c₄ = vAdd_2 v W ∧ vAdd v W'.c₆ = vAdd_3 v W ∧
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
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩


end Local

variable {F : Type} [Field F] [NumberField F]

private lemma heightOneSpectrumDistinct (y : F) (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v hvImpl => ?_
  rcases lt_or_gt_of_ne hvImpl with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
  · exact Or.inl h

private lemma minDiscOrdEqCondExp (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0)
    (h6Impl : W.c₆ ≠ 0) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S,
      minDiscOrd v W = 0 ∧ condExp v W = 0 ∧ vAdd_2 v W = 0 ∧ vAdd_3 v W = 0 ∧
      minVAdd_2 v W = 0 ∧ vAdd v (6 : F) = 0 ∧
      v.valuation F (jInv W / 1728) = 1 ∧ v.valuation F (jInv W / 1728 - 1) = 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv W / 1728 ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero _ h4) hΔ) h1728
  have hx1 : jInv W / 1728 - 1 ≠ 0 := by
    have e : jInv W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
      rw [jInv, div_div, div_sub_one (mul_ne_zero hΔ h1728), mul_comm W.Δ]
      congr 1
      linear_combination -W.c_relation
    rw [e]
    exact div_ne_zero (pow_ne_zero _ h6Impl) (mul_ne_zero h1728 hΔ)
  set L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 1728, 6, jInv W / 1728,
    jInv W / 1728 - 1] with hL
  have hfin : (⋃ y ∈ {y | y ∈ L}, {v : HeightOneSpectrum (𝓞 F) |
      y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite := by
    refine (L.finite_toSet).biUnion fun y _ => ?_
    by_cases hy : y = 0
    · simp [hy]
    · exact (heightOneSpectrumDistinct y hy).subset fun v hvImpl => hvImpl.2
  refine ⟨hfin.toFinset, fun v hvImpl => ?_⟩
  have hu : ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro y hy hy0
    by_contra hNeInProof
    exact hvImpl (hfin.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, hNeInProof⟩))
  have hint : ∀ y ∈ L, DivAt v y 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [DivAt, hy0]
    · simp [DivAt, hu y hy hy0]
  have o : ∀ y ∈ L, y ≠ 0 → vAdd v y = 0 := fun y hy hy0 =>
    (redIff_2 v hy0).1 (hu y hy hy0)
  have hVariableChangeA_2 := o W.Δ (by simp [hL]) hΔ
  have mulBoundInProof_4 := o W.c₄ (by simp [hL]) h4
  have powDivisibility_2 := o W.c₆ (by simp [hL]) h6Impl
  have hVariableChangeA_4 := o 1728 (by simp [hL]) h1728
  have hVariableChangeA_5 := o 6 (by simp [hL]) (by norm_num)
  have hminImpl : minDiscOrd v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    refine ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp [hL]), hint _ (by simp [hL]),
      hint _ (by simp [hL]), hint _ (by simp [hL]), hint _ (by simp [hL])⟩, ?_⟩
    rw [divAtIffVAdd v hΔ, hVariableChangeA_2]
    norm_num
  have hs : vAddMinDiscOrd v W = 0 := by simp [vAddMinDiscOrd, hVariableChangeA_2, hminImpl]
  refine ⟨hminImpl, by simp [condExp, hminImpl], by simp [vAdd_2, mulBoundInProof_4, hs],
    by simp [vAdd_3, powDivisibility_2, hs], by simp [minVAdd_2, vAdd_2, vAdd_3, mulBoundInProof_4, powDivisibility_2, hs, hminImpl, hVariableChangeA_4],
    hVariableChangeA_5, hu _ (by simp [hL]) hx, hu _ (by simp [hL]) hx1⟩

private lemma withZeroIdentity_3 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma logEqVAdd_2 (v : HeightOneSpectrum (𝓞 F)) {c : F} (hc : c ≠ 0) :
    log ‖FinitePlace.embedding v c‖ =
      -((vAdd v c : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hvImpl : v.valuation F c ≠ 0 := (v.valuation F).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvImpl, NNReal.coe_zpow,
    Real.log_zpow, withZeroIdentity_3 hvImpl, vAdd]
  push_cast
  ring

private lemma mulSupportIdentity {c : F} (hc : c ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖) =
      (fun w : FinitePlace F => w c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma supportEqLog_3 {c : F} (hc : c ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (vAdd v c : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd v c : ℝ) * log (Ideal.absNorm v.asIdeal) =
        log |(Algebra.norm ℚ c : ℝ)| := by
  obtain ⟨hfin, hprodImpl⟩ := mulSupportIdentity hc
  have hfunImpl : (fun v : HeightOneSpectrum (𝓞 F) =>
      (vAdd v c : ℝ) * log (Ideal.absNorm v.asIdeal)) =
      fun v => -log ‖FinitePlace.embedding v c‖ := by
    funext v
    rw [logEqVAdd_2 v hc, neg_neg]
  rw [hfunImpl]
  refine ⟨hfin.subset fun v hvImpl => ?_, ?_⟩
  · intro h1
    apply hvImpl
    simp [show ‖FinitePlace.embedding v c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun v =>
      norm_pos_iff.mpr ((map_ne_zero _).mpr hc), hprodImpl, Real.log_inv, neg_neg]

private lemma oneLeVAdd (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : 0 < m)
    (h : v.valuation F (m : F) ≠ 1) : 1 ≤ vAdd v (m : F) := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h0 := vAddNonneg v m hm0
  have h1 : vAdd v (m : F) ≠ 0 := fun h' => h ((redIff_2 v hm0).2 h')
  omega

private lemma vAddLeFinrank_4 (m : ℕ) (hm : 0 < m) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (vAdd v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * log m := by
  classical
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨hfin, hsum⟩ := supportEqLog_3 hm0
  have hnorm : (Algebra.norm ℚ (m : F) : ℝ) = (m : ℝ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
    push_cast
    rfl
  rw [hnorm, abs_of_nonneg (by positivity), Real.log_pow] at hsum
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F),
      0 ≤ (vAdd v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    refine mul_nonneg (by exact_mod_cast vAddNonneg v m hm0) (Real.log_nonneg ?_)
    have : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset)
    (fun v hvImpl => Finset.mem_union_right _ (hfin.mem_toFinset.2 hvImpl))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun v _ _ => hnn v)

private lemma heightLeFinrank_7 : Height.logHeight₁ (1728 : F) ≤ finrank ℚ F * log 1728 := by
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range 1728) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero] at h
  rw [totalWeight_eq_finrank] at h
  push_cast at h
  exact h

private lemma logBound_200 (y : F) : ht y - log 1728 ≤ ht (y / 1728) := by
  have h := Height.logHeight₁_mul_le (1728 : F) (y / 1728)
  rw [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0)] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 := heightLeFinrank_7 (F := F)
  unfold ht
  rw [sub_le_iff_le_add, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

private lemma logarithmicRadicalLeLog_2 : logarithmicRadical (-1 : F) ≤ log 2 := by
  have h2 : ((2 : ℕ) : F) ≠ 0 := by norm_num
  set T := (heightOneSpectrumDistinct ((2 : ℕ) : F) h2).toFinset
  have hsetImpl : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1} = {v | v.valuation F ((2 : ℕ) : F) ≠ 1} := by
    ext v
    have : (-1 - 1 : F) = -((2 : ℕ) : F) := by norm_num
    simp [this, Valuation.map_neg]
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1), log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) := by
    change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1}, log (Ideal.absNorm v.asIdeal)) = _
    rw [hsetImpl]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  have hle : ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ T, (vAdd v ((2 : ℕ) : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    refine Finset.sum_le_sum fun v hvImpl => ?_
    have hv' : v.valuation F ((2 : ℕ) : F) ≠ 1 := by simpa [T] using hvImpl
    have h1 : (1 : ℝ) ≤ vAdd v ((2 : ℕ) : F) := by
      exact_mod_cast oneLeVAdd v 2 (by norm_num) hv'
    nlinarith [Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal)]
  have hS := vAddLeFinrank_4 (F := F) 2 (by norm_num) T
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logarithmicRadical
  rw [hsum, div_le_iff₀ hd]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hS
  linarith

private lemma maxLeAdd_4 (ε E h G I BallSigCondition SubmoduleSpanCondition_5 subringMvPolynomial_2 O D J : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 5)
    (hG : 0 ≤ G) (hO : O ≤ log 6) (hloc : I + G ≤ BallSigCondition + SubmoduleSpanCondition_5 + subringMvPolynomial_2 + 4 * O) (hD : D ≤ h + G)
    (hA : 3 * BallSigCondition ≤ h + G) (hB : 2 * SubmoduleSpanCondition_5 ≤ h + G + log 2) (isIntegralInProof_181 : h ≤ (1 + ε) * I + E)
    (hJImpl : J ≤ h) (differentiableOnEqExp : log 2 / 2 + 4 * log 6 ≤ 8) :
    (1 - 5 * ε) / 6 * max D J ≤ (1 + ε) * (subringMvPolynomial_2 + 8) + E := by
  have hmax : max D J ≤ h + G := max_le hD (by linarith)
  have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : 0 ≤ 1 + ε := by linarith
  have key : (1 - 5 * ε) / 6 * (h + G) ≤ (1 + ε) * (subringMvPolynomial_2 + 8) + E := by
    nlinarith [mul_le_mul_of_nonneg_left hloc h1, mul_le_mul_of_nonneg_left hA h1,
      mul_le_mul_of_nonneg_left hB h1, mul_le_mul_of_nonneg_left hO h1,
      mul_le_mul_of_nonneg_left differentiableOnEqExp h1, mul_nonneg hε0.le hG]
  exact (mul_le_mul_of_nonneg_left hmax hc).trans key

private lemma logIdentity_6 : log 2 / 2 + 4 * log 6 ≤ 8 := by
  have h2 := Real.log_two_lt_d9
  have hLogEqLogLeSubOneOfPos_4 : log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h9Impl : log 9 = 3 * log 2 + log (9 / 8) := by
    rw [show (9 : ℝ) = 2 ^ 3 * (9 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h3 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h6Impl : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  nlinarith

theorem logIdentityLog : RelativeInequalityAtCondition := by
  intro d ε A hε0 hε isIntegralInProof_181 locInProof_62 hZP disjointInProof_22 F _ _ hd W hΔ
  have differentiableOnEqExp := logIdentity_6
  have hl2Impl : 0 < log 2 := Real.log_pos (by norm_num)
  have hOneBound_36 : log 2 ≤ log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have hDPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hwt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hCf : 0 ≤ logTameCond W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _) (hwt v)) hDPos.le
  by_cases hspImpl : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := disjointInProof_22 F W hΔ hspImpl
    have hE : -((1 + ε) * log 2) ≤ A * (1 + log |(discr F : ℝ)|) := by
      have h1 := isIntegralInProof_181 F hd (-1) (by norm_num) (by norm_num)
      have h0 : ht (-1 : F) = 0 := by simp [ht, Height.logHeight₁_neg]
      have h2 := logarithmicRadicalLeLog_2 (F := F)
      nlinarith
    have hJImpl : ht (jInv W) - log 1728 ≤ 0 := by
      rcases hspImpl with h4 | h6Impl
      · have : jInv W = 0 := by simp [jInv, h4]
        rw [this]
        simp [ht, Real.log_nonneg]
      · have : jInv W = 1728 := by
          unfold jInv
          rw [div_eq_iff hΔ]
          linear_combination -(W.c_relation) + W.c₆ * h6Impl
        have h := logBound_200 (1728 : F)
        rw [this]
        rw [div_self (by norm_num)] at h
        simpa [ht] using h
    have hM : max (logMinDisc W) (ht (jInv W) - log 1728) ≤ 5 * logTameCond W + 12 * log 6 :=
      max_le hS (by linarith)
    have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
    refine (mul_le_mul_of_nonneg_left hM hc).trans ?_
    nlinarith [mul_nonneg hε0.le hCf, mul_nonneg hε0.le (hl2Impl.le.trans hOneBound_36),
      mul_nonneg hε0.le hl2Impl.le]
  simp only [not_or] at hspImpl
  obtain ⟨h4, h6Impl⟩ := hspImpl
  have hx0 : jInv W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) (by norm_num)
  have hx1Impl : jInv W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    unfold jInv
    field_simp
    linear_combination -W.c_relation
  have hx1 : jInv W / 1728 ≠ 1 := by
    intro h
    rw [h, sub_self] at hx1Impl
    exact div_ne_zero (pow_ne_zero 2 h6Impl) (mul_ne_zero (by norm_num) hΔ) hx1Impl.symm
  have hVariableChangeA_6 := isIntegralInProof_181 F hd _ hx0 hx1
  obtain ⟨hD, hA, hB⟩ := hZP F W hΔ h4 h6Impl
  obtain ⟨S, hS⟩ := minDiscOrdEqCondExp W hΔ h4 h6Impl
  have conv : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ S, f v = 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v hvImpl => by
      by_contra h
      exact hvImpl (hf v h)
  have hmodImpl : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ vAdd_2 v W ∧ 0 ≤ vAdd_3 v W := by
    intro v
    obtain ⟨W₀, monicInProof_36, hminImpl⟩ : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) :=
      Nat.sInf_mem (flatLeCard v W hΔ)
    obtain ⟨-, -, -, ha0, hb0Impl⟩ := vAddEqMinDiscOrd v hΔ h4 h6Impl monicInProof_36 hminImpl
    exact ⟨ha0, hb0Impl⟩
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ minVAdd_2 v W := by
    intro v
    have h1728 := (vAddNonneg_3 v).1
    have := hmodImpl v
    unfold minVAdd_2
    omega
  have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast hg v) (hwt v)) hDPos.le
  have hO : (∑ v ∈ S, (vAdd v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      log 6 := by
    have h := vAddLeFinrank_4 (F := F) 6 (by norm_num) S
    push_cast at h
    rw [div_le_iff₀ hDPos]
    linarith
  have key : ∀ v ∈ S, ((if v.valuation F (jInv W / 1728) ≠ 1 ∨
        v.valuation F (jInv W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) ≤
      (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((vAdd v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have hl := locInProof_62 F v W hΔ h4 h6Impl
    have hw := hwt v
    split_ifs at hl ⊢
    · have h' : ((minVAdd_2 v W : ℤ) : ℝ) + 1 ≤ (vAdd_2 v W : ℝ) + vAdd_3 v W +
          (condExp v W : ℝ) + 4 * (vAdd v (6 : F) : ℝ) := by exact_mod_cast hl
      nlinarith
    · have h' : ((minVAdd_2 v W : ℤ) : ℝ) ≤ (vAdd_2 v W : ℝ) + vAdd_3 v W +
          (condExp v W : ℝ) + 4 * (vAdd v (6 : F) : ℝ) := by exact_mod_cast (by simpa using hl)
      nlinarith
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have equivRefl : logarithmicRadical (jInv W / 1728) = (∑ v ∈ S, if v.valuation F (jInv W / 1728) ≠ 1 ∨
      v.valuation F (jInv W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) /
      finrank ℚ F := by
    unfold logarithmicRadical
    congr 1
    rw [conv]
    · exact Finset.sum_congr rfl fun v _ => finsum_eq_if
    · intro v hvImpl
      obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hS v hvImpl
      rw [finsum_eq_if]
      simp [h1, h2]
  have hDLeG := conv (fun v => (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v hvImpl => by simp [(hS v hvImpl).2.2.2.2.1]
  have eA := conv (fun v => (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v hvImpl => by simp [(hS v hvImpl).2.2.1]
  have eB := conv (fun v => (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v hvImpl => by simp [(hS v hvImpl).2.2.2.1]
  have eCImpl := conv (fun v => (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v hvImpl => by simp [(hS v hvImpl).2.1]
  have hloc : logarithmicRadical (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F + logTameCond W +
        4 * ((∑ v ∈ S, (vAdd v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) := by
    rw [equivRefl, hDLeG, eA, eB, logTameCond, eCImpl, mul_div_assoc', ← add_div, ← add_div,
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum hDPos.le
  exact maxLeAdd_4 ε _ _ _ _ _ _ _ _ _ _ hε0 hε hG hO hloc hD hA hB hVariableChangeA_6
    (logBound_200 _) differentiableOnEqExp

end Corollaries
