module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic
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
  have h1728 := vAddNonneg v 1728 (by norm_num)
  push_cast at h1728
  unfold minVAdd_2
  omega

private lemma condExpIdentity {W : WeierstrassCurve F} (hint : IntegralAt v W)
    (hΔ : v.valuation F W.Δ = 1) (h₄ : v.valuation F W.c₄ = 1) (h₆ : v.valuation F W.c₆ = 1)
    (h1728 : v.valuation F (1728 : F) = 1) :
    condExp v W = 0 ∧ vAdd_2 v W = 0 ∧ vAdd_3 v W = 0 ∧ minVAdd_2 v W = 0 := by
  have ho : ∀ y : F, v.valuation F y = 1 → vAdd v y = 0 := fun y h => by simp [vAdd, h]
  have hn : minDiscOrd v W = 0 := by
    unfold minDiscOrd
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ W).symm⟩, hint⟩, ?_⟩)
    rw [DivAt, hΔ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hs : vAddMinDiscOrd v W = 0 := by simp [vAddMinDiscOrd, ho _ hΔ, hn]
  refine ⟨by simp [condExp, hn], ?_, ?_, ?_⟩
  · simp [vAdd_2, hs, ho _ h₄]
  · simp [vAdd_3, hs, ho _ h₆]
  · simp [minVAdd_2, vAdd_2, vAdd_3, hs, ho _ h₄, ho _ h₆, ho _ h1728, hn]

end Local

variable {F : Type} [Field F] [NumberField F]

private lemma heightOneSpectrumDistinct {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hfin : ∀ c : 𝓞 F, c ≠ 0 → {v : HeightOneSpectrum (𝓞 F) | c ∈ v.asIdeal}.Finite :=
    fun c hc => (Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hc)).subset
      fun v hvImpl => Ideal.dvd_span_singleton.2 hvImpl
  have honeImpl : ∀ (v : HeightOneSpectrum (𝓞 F)) (c : 𝓞 F), c ∉ v.asIdeal →
      v.valuation F (algebraMap (𝓞 F) F c) = 1 := fun v c hc =>
    le_antisymm (v.valuation_le_one c) (not_lt.1 fun h => hc ((v.valuation_lt_one_iff_mem c).1 h))
  refine ((hfin a ha0).union (hfin b hb0Impl)).subset fun v hvImpl => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  exact hvImpl (by rw [map_div₀, honeImpl v a h.1, honeImpl v b h.2, div_one])

private lemma vAddEqFinrank (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∉ T, v.valuation F (6 : F) = 1) :
    ∑ v ∈ T, (vAdd v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) = finrank ℚ F * log 6 := by
  have h6Impl : (6 : F) ≠ 0 := by norm_num
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-vAdd v (6 : F)) := by
    intro v
    rw [FinitePlace.norm_embedding', maximalIdealEqWithZero v h6Impl,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have key : ∀ (k : ℤ) (h : WithZero.exp k ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = k :=
      fun k h => rfl
    simp [key]
  have hp := FinitePlace.prod_eq_inv_abs_norm h6Impl
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at hp
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v hvImpl => by
      by_contra h
      exact (Function.mem_mulSupport.1 hvImpl) (by rw [hnorm]; simp [vAdd, hT v h])] at hp
  have hn : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hn] at hp
  have differentiableOnEqExp := congrArg Real.log hp
  rw [Real.log_prod fun v _ => by rw [hnorm]; exact (zpow_pos (hpos v) _).ne'] at differentiableOnEqExp
  simp only [hnorm, Real.log_zpow] at differentiableOnEqExp
  push_cast at differentiableOnEqExp
  rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow] at differentiableOnEqExp
  have e : ∑ v ∈ T, (vAdd v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      -∑ v ∈ T, (-(vAdd v (6 : F) : ℝ)) * log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, differentiableOnEqExp]
  ring

private lemma heightOneSpectrumBound_4 (hloc : NumberFieldHeightOneSpectrum_5) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (hValueNeZero_19 : W.c₆ ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logarithmicRadical (jInv W / 1728) ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F +
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logTameCond W + 4 * log 6 := by
  classical
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : jInv W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have hx1 : jInv W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    rw [jInv]
    field_simp
    linear_combination (-1 : F) * W.c_relation
  have hPowLeS_5 : jInv W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact div_ne_zero (pow_ne_zero _ hValueNeZero_19) (mul_ne_zero h1728 hΔ)
  set x := jInv W / 1728 with hx
  let L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 6, 1728, x, x - 1]
  have hS : (⋃ y ∈ {y | y ∈ L},
      {v : HeightOneSpectrum (𝓞 F) | y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite :=
    Set.Finite.biUnion (List.finite_toSet L) fun y _ => by
      by_cases hy : y = 0
      · simp [hy]
      · exact (heightOneSpectrumDistinct hy).subset fun v hvImpl => hvImpl.2
  set T := hS.toFinset
  have good : ∀ v ∉ T, ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro v hvImpl y hy hy0
    by_contra h
    exact hvImpl (hS.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, h⟩))
  have hint : ∀ v ∉ T, IntegralAt v W := by
    intro v hvImpl
    have hd : ∀ y ∈ L, DivAt v y 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [DivAt, hy0]
      · simp [DivAt, good v hvImpl y hy hy0]
    exact ⟨hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]),
      hd _ (by simp [L])⟩
  have hzeroImpl : ∀ v ∉ T, condExp v W = 0 ∧ vAdd_2 v W = 0 ∧ vAdd_3 v W = 0 ∧
      minVAdd_2 v W = 0 := fun v hvImpl =>
    condExpIdentity v (hint v hvImpl) (good v hvImpl _ (by simp [L]) hΔ) (good v hvImpl _ (by simp [L]) hc₄)
      (good v hvImpl _ (by simp [L]) hValueNeZero_19) (good v hvImpl _ (by simp [L]) h1728)
  have hPowMembership : ∀ v ∉ T, v.valuation F (6 : F) = 1 := fun v hvImpl =>
    good v hvImpl _ (by simp [L]) (by norm_num)
  have hUnivGtGood : ∀ v ∉ T, ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := fun v hvImpl => by
    rw [not_or, not_not, not_not]
    exact ⟨good v hvImpl _ (by simp [L]) hx0, good v hvImpl _ (by simp [L]) hPowLeS_5⟩
  have hsupp : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ T, φ v = 0) →
      ∑ᶠ v, φ v * log (Ideal.absNorm v.asIdeal) = ∑ v ∈ T, φ v * log (Ideal.absNorm v.asIdeal) := by
    intro φ hφ
    refine finsum_eq_sum_of_support_subset _ fun v hvImpl => ?_
    by_contra h
    exact (Function.mem_support.1 hvImpl) (by simp [hφ v h])
  have hDLeG := hsupp (fun v => (minVAdd_2 v W : ℝ)) fun v hvImpl => by simp [(hzeroImpl v hvImpl).2.2.2]
  have eA := hsupp (fun v => (vAdd_2 v W : ℝ)) fun v hvImpl => by simp [(hzeroImpl v hvImpl).2.1]
  have eB := hsupp (fun v => (vAdd_3 v W : ℝ)) fun v hvImpl => by simp [(hzeroImpl v hvImpl).2.2.1]
  have iooCarrier := hsupp (fun v => (condExp v W : ℝ)) fun v hvImpl => by simp [(hzeroImpl v hvImpl).1]
  have matrixInProof_52 : logarithmicRadical x = (∑ v ∈ T, if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
      log (Ideal.absNorm v.asIdeal : ℝ) else 0) / finrank ℚ F := by
    rw [logarithmicRadical]
    congr 1
    rw [finsum_congr fun v => finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v hvImpl => ?_
    by_contra h
    exact (Function.mem_support.1 hvImpl) (ite_eq_right (hUnivGtGood v h))
  rw [hDLeG, eA, eB, matrixInProof_52, logTameCond, iooCarrier]
  have hptImpl : ∀ v ∈ T, (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      (vAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (vAdd_3 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((vAdd v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have h := hloc F v W hΔ hc₄ hValueNeZero_19
    rw [← hx] at h
    have hw : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    split_ifs at h ⊢
    · have h' : (minVAdd_2 v W : ℝ) + 1 ≤
          (vAdd_2 v W : ℝ) + vAdd_3 v W + condExp v W + 4 * vAdd v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (minVAdd_2 v W : ℝ) + 0 ≤
          (vAdd_2 v W : ℝ) + vAdd_3 v W + condExp v W + 4 * vAdd v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum hptImpl
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [vAddEqFinrank T hPowMembership] at hsum
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h4 : 4 * log 6 = 4 * ((finrank ℚ F : ℝ) * log 6) / finrank ℚ F := by
    field_simp
  rw [h4, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem logExp_5 : CorollariesCondition_85 := by
  intro hloc hmonicInProof jInvInProof_2 hgcd F _ _ W ε B hΔ hε hLtInProof_11 hB habc
  have hl2Impl : log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have he := Real.exp_one_gt_d9
  have hOneBound_36 : log 6 < 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h2]
    nlinarith
  have hLogEqBy_140 : log 1728 < 9 := by
    have h9Impl : Real.exp 9 = Real.exp 1 ^ 9 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h9Impl]
    have memComplSingletonIff_3 : (2.7 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at memComplSingletonIff_3 ⊢
    linarith
  have hLogEqLogNonneg_66 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have hLogEqLogNonneg_85 : 0 ≤ log 1728 := Real.log_nonneg (by norm_num)
  have hf : 0 ≤ logTameCond W := div_nonneg (finsum_nonneg fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have hcoefImpl : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  by_cases hc : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0
  · obtain ⟨hc₄, hValueNeZero_19⟩ := hc
    have hFinrankIdentity := habc hc₄ hValueNeZero_19
    obtain ⟨-, h3, h2⟩ := hmonicInProof F W hΔ hc₄ hValueNeZero_19
    have hn := hgcd F W hΔ hc₄ hValueNeZero_19
    have hl := heightOneSpectrumBound_4 hloc hΔ hc₄ hValueNeZero_19
    have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minVAdd_2 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
      div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast valueNonneg_167 v hΔ hc₄ hValueNeZero_19)
        (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minVAdd_2 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = G at hl hG h3 h2 hn
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_2 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = A at hl h3
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd_3 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = BbImpl at hl h2
    generalize logarithmicRadical (jInv W / 1728) = N at hl hFinrankIdentity
    generalize ht (jInv W / 1728) = h at hFinrankIdentity h3 h2 hn
    generalize logTameCond W = f at hl hf ⊢
    generalize naiveCurveHeight W = n at hn ⊢
    have e1 : N ≤ (h + G) / 3 + (h + G + log 2) / 2 + f + 4 * log 6 - G := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have e3Impl : 0 ≤ ε * G := mul_nonneg hε.le hG
    have e4 := mul_le_mul_of_nonneg_left hn hcoefImpl
    nlinarith
  · have hc' : W.c₄ = 0 ∨ W.c₆ = 0 := by tauto
    have hs := jInvInProof_2 F W hΔ hc'
    have htermImpl : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤ log 1728 := by
      intro σ
      rcases hc' with h | h
      · simp [jInv, h, hLogEqLogNonneg_85]
      · have hj : jInv W = 1728 := by
          rw [jInv, div_eq_iff hΔ]
          linear_combination (-1 : F) * W.c_relation + W.c₆ * h
        rw [hj, map_ofNat]
        norm_num
    have hExpBound_8 : (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) / finrank ℚ F ≤ log 1728 := by
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      rw [div_le_iff₀ hd]
      calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤ ∑ _σ : F →+* ℂ, log 1728 :=
            Finset.sum_le_sum fun σ _ => htermImpl σ
        _ = log 1728 * finrank ℚ F := by
            rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
            ring
    have hValuationLeOne : naiveCurveHeight W ≤ 5 * logTameCond W + 12 * log 6 + log 1728 := by
      rw [naiveCurveHeight]
      linarith
    generalize logTameCond W = f at hf hValuationLeOne ⊢
    generalize naiveCurveHeight W = n at hValuationLeOne ⊢
    have e4 := mul_le_mul_of_nonneg_left hValuationLeOne hcoefImpl
    have e5 : 0 ≤ ε * (5 * f + 12 * log 6 + log 1728) := mul_nonneg hε.le (by linarith)
    have e6 : 0 ≤ ε * (f + 9 - log 2) := mul_nonneg hε.le (by linarith)
    nlinarith

end Corollaries
