module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section

namespace Corollaries

open IsDedekindDomain NumberField Real Module Height AbcStatement

variable {F : Type} [Field F] [NumberField F]

section Local

variable (v : HeightOneSpectrum (𝓞 F))

private lemma maximalIdealEqWithZero {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-vAdd v x) := by
  rw [vAdd, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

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

private lemma vAddEqZero_7 {x : F} (hx : x ≠ 0) (h : v.valuation F x = 1) : vAdd v x = 0 := by
  rw [maximalIdealEqWithZero v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero] at h
  exact h

private lemma minLeVAdd {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    min (vAdd v a) (vAdd v b) ≤ vAdd v (a - b) := by
  have h := Valuation.map_sub (v.valuation F) a b
  rw [maximalIdealEqWithZero v hab, maximalIdealEqWithZero v ha, maximalIdealEqWithZero v hb] at h
  rcases le_total (-vAdd v a) (-vAdd v b) with h' | h'
  · rw [max_eq_right (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega
  · rw [max_eq_left (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega

private lemma vAddIdentity_21 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc4Impl : W.c₄ ≠ 0) :
    vAdd v (jInv W / 1728) = 3 * vAdd v W.c₄ - vAdd v W.Δ - vAdd v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have e : jInv W / 1728 = W.c₄ ^ 3 * (W.Δ⁻¹ * (1728 : F)⁻¹) := by
    rw [jInv]
    ring
  rw [e, vAddIdentity_2 v (pow_ne_zero 3 hc4Impl) (mul_ne_zero (inv_ne_zero hΔ) (inv_ne_zero h1728)),
    vAddIdentity_2 v (inv_ne_zero hΔ) (inv_ne_zero h1728), vAddIdentity_3, vAddIdentity_4, vAddIdentity_4]
  push_cast
  ring

private lemma minDiscOrdLeMax_2 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc4Impl : W.c₄ ≠ 0)
    (hc6Impl : W.c₆ ≠ 0) :
    (minDiscOrd v W : ℤ) + vAdd v (1728 : F) ≤
      max 0 (-vAdd v (jInv W / 1728)) + minVAdd_2 v W := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
  have h6Impl : min (vAdd v (W.c₄ ^ 3)) (vAdd v (1728 * W.Δ)) ≤ vAdd v (W.c₆ ^ 2) := by
    rw [hrel]
    exact minLeVAdd v (pow_ne_zero 3 hc4Impl) (mul_ne_zero h1728 hΔ)
      (hrel ▸ pow_ne_zero 2 hc6Impl)
  rw [vAddIdentity_3, vAddIdentity_3, vAddIdentity_2 v h1728 hΔ] at h6Impl
  rw [vAddIdentity_21 v hΔ hc4Impl]
  simp only [minVAdd_2, vAdd_2, vAdd_3, vAddMinDiscOrd]
  push_cast at h6Impl ⊢
  omega

end Local

section Finite

private lemma logPos_4 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma withZeroMulIntEqPow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma finitePlaceEqIdeal_3 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    FinitePlace.mk v y = (Ideal.absNorm v.asIdeal : ℝ) ^ (-vAdd v y) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', maximalIdealEqWithZero v hy, withZeroMulIntEqPow]
  push_cast
  rfl

private lemma logEqVAdd_5 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    log (FinitePlace.mk v y) = -(vAdd v y : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finitePlaceEqIdeal_3 v hy, Real.log_zpow]
  push_cast
  ring

private lemma logEqMax_3 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    posLog (FinitePlace.mk v y) =
      ((max 0 (-vAdd v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [posLog, logEqVAdd_5 v hy]
  have hL := logPos_4 v
  rcases le_total 0 (-vAdd v y) with h | h
  · rw [max_eq_right h, max_eq_right]
    · push_cast
      ring
    · have : (0 : ℝ) ≤ -(vAdd v y : ℝ) := by exact_mod_cast h
      nlinarith
  · rw [max_eq_left h, max_eq_left]
    · simp
    · have : -(vAdd v y : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith

private lemma supportHeightOneSpectrum (y : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace F ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 F) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v hvImpl ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at hvImpl ⊢
  intro h1
  exact hvImpl (by rw [h1, Real.posLog_one])

private lemma heightOneSpectrumDistinct {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((supportHeightOneSpectrum y).union (supportHeightOneSpectrum y⁻¹)).subset fun v hvImpl ↦ ?_
  have hv' : vAdd v y ≠ 0 := by
    intro h
    apply hvImpl
    rw [maximalIdealEqWithZero v hy, h, neg_zero, WithZero.exp_zero]
  have hL := logPos_4 v
  simp only [Set.mem_union, Function.mem_support]
  rw [logEqMax_3 v hy, logEqMax_3 v (inv_ne_zero hy), vAddIdentity_4]
  rcases lt_or_gt_of_ne hv' with h | h
  · left
    have : (0 : ℝ) < ((max 0 (-vAdd v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity
  · right
    have : (0 : ℝ) < ((max 0 (- -vAdd v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity

private lemma heightOneSpectrumDivAt_2 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v y 0}.Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [DivAt, hy]
  refine (heightOneSpectrumDistinct hy).subset fun v hvImpl h ↦ hvImpl ?_
  simp [DivAt, h]

private lemma minDiscOrdEqZero_2 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hW : IntegralAt v W) (hΔ : v.valuation F W.Δ = 1) : minDiscOrd v W = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hW⟩, ?_⟩)
  simp only [DivAt, hΔ, zero_add, Nat.cast_one]
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private def primesInProof_7 (W : WeierstrassCurve F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ IntegralAt v W} ∪ {v | v.valuation F W.Δ ≠ 1} ∪ {v | v.valuation F W.c₄ ≠ 1} ∪
    {v | v.valuation F W.c₆ ≠ 1} ∪ {v | v.valuation F (1728 : F) ≠ 1}

private lemma primesInProof_9 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc4Impl : W.c₄ ≠ 0)
    (hc6Impl : W.c₆ ≠ 0) : (primesInProof_7 W).Finite := by
  refine ((((?_ : Set.Finite _).union (heightOneSpectrumDistinct hΔ)).union
    (heightOneSpectrumDistinct hc4Impl)).union (heightOneSpectrumDistinct hc6Impl)).union
    (heightOneSpectrumDistinct (by norm_num))
  refine ((((heightOneSpectrumDivAt_2 W.a₁).union (heightOneSpectrumDivAt_2 W.a₂)).union
    (heightOneSpectrumDivAt_2 W.a₃)).union ((heightOneSpectrumDivAt_2 W.a₄).union
    (heightOneSpectrumDivAt_2 W.a₆))).subset fun v hvImpl ↦ ?_
  simp only [Set.mem_ofPred_eq, IntegralAt, not_and_or] at hvImpl
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

private lemma minDiscOrdEqVAdd {W : WeierstrassCurve F} {v : HeightOneSpectrum (𝓞 F)}
    (hΔ : W.Δ ≠ 0) (hc4Impl : W.c₄ ≠ 0) (hc6Impl : W.c₆ ≠ 0) (hvImpl : v ∉ primesInProof_7 W) :
    minDiscOrd v W = 0 ∧ vAdd v (1728 : F) = 0 ∧ minVAdd_2 v W = 0 := by
  simp only [primesInProof_7, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hvImpl
  obtain ⟨⟨⟨⟨hW, hValuationEqWithZero⟩, hPowEqAlgebraMap⟩, hValuationEqOne_2⟩, hValuationIdentity_17⟩ := hvImpl
  have hn := minDiscOrdEqZero_2 hW hValuationEqWithZero
  have h1728 := vAddEqZero_7 v (by norm_num) hValuationIdentity_17
  have hPosLog_12 := vAddEqZero_7 v hΔ hValuationEqWithZero
  have resInProof_23 := vAddEqZero_7 v hc4Impl hPowEqAlgebraMap
  have hMonoIdentity_22 := vAddEqZero_7 v hc6Impl hValuationEqOne_2
  refine ⟨hn, h1728, ?_⟩
  simp only [minVAdd_2, vAdd_2, vAdd_3, vAddMinDiscOrd, hn, h1728, hPosLog_12, resInProof_23, hMonoIdentity_22]
  norm_num

private lemma heightOneSpectrumEqFinrank_6 :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hprodImpl := FinitePlace.prod_eq_inv_abs_norm h1728
  have hnorm : Algebra.norm ℚ (1728 : F) = 1728 ^ finrank ℚ F := by
    rw [show (1728 : F) = algebraMap ℚ F 1728 by norm_num, Algebra.norm_algebraMap]
  rw [hnorm] at hprodImpl
  have differentiableOnEqExp := congrArg Real.log hprodImpl
  rw [Real.log_finprod (f := fun w : FinitePlace F ↦ w (1728 : F))
    fun w ↦ FinitePlace.pos_iff.2 h1728] at differentiableOnEqExp
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk v (1728 : F)) =
      ∑ᶠ w : FinitePlace F, log (w (1728 : F)) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log (w (1728 : F)))
  rw [← h1] at differentiableOnEqExp
  have h2 : ∀ v : HeightOneSpectrum (𝓞 F), (vAdd v (1728 : F) : ℝ) *
      log (Ideal.absNorm v.asIdeal) = -log (FinitePlace.mk v (1728 : F)) := by
    intro v
    rw [logEqVAdd_5 v h1728]
    ring
  simp_rw [h2]
  rw [finsum_neg_distrib, differentiableOnEqExp]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  ring

end Finite

private lemma sumEqInfinitePlace_3 (f : ℝ → ℝ) (y : F) :
    ∑ σ : F →+* ℂ, f ‖σ y‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * f (w y) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f (w y)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  obtain rfl := (Finset.mem_filter.1 hφ).2
  rfl

private lemma logLeInfinitePlace (W : WeierstrassCurve F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w (jInv W / 1728)) +
        finrank ℚ F * log 1728 := by
  rw [← sumEqInfinitePlace_3 (fun t ↦ posLog t)]
  have h : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤ log 1728 + posLog ‖σ (jInv W / 1728)‖ := by
    intro σ
    have e : jInv W = 1728 * (jInv W / 1728) := by
      rw [mul_div_cancel₀ _ (by norm_num)]
    rw [← Real.posLog_eq_log_max_one (norm_nonneg _), e, map_mul, norm_mul, map_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (1728 : F) ≠ 0)]
    calc posLog (‖(1728 : ℂ)‖ * ‖σ (jInv W / 1728)‖)
        ≤ posLog ‖(1728 : ℂ)‖ + posLog ‖σ (jInv W / 1728)‖ := Real.posLog_mul
      _ = log 1728 + posLog ‖σ (jInv W / 1728)‖ := by
        rw [Real.posLog_eq_log (by norm_num)]
        norm_num
  calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)
      ≤ ∑ σ : F →+* ℂ, (log 1728 + posLog ‖σ (jInv W / 1728)‖) := Finset.sum_le_sum fun σ _ ↦ h σ
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
        nsmul_eq_mul]
      ring

theorem jInvFinrank : NumberFieldWeierstrassCurveCondition_55 := by
  intro F _ _ W hΔ hc4Impl hc6Impl
  set x := jInv W / 1728 with hx
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hS := primesInProof_9 hΔ hc4Impl hc6Impl
  have hsub : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v, v ∉ primesInProof_7 W → f v = 0) →
      (Function.support f).Finite := fun f hf ↦
    hS.subset fun v hvImpl ↦ by_contra fun h ↦ hvImpl (hf v h)
  have existsSubmonoidClosure :
      (Function.support fun v ↦ (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v hvImpl ↦ by simp [(minDiscOrdEqVAdd hΔ hc4Impl hc6Impl hvImpl).1]
  have hSqrtLePow_2 :
      (Function.support fun v ↦ (vAdd v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v hvImpl ↦ by simp [(minDiscOrdEqVAdd hΔ hc4Impl hc6Impl hvImpl).2.1]
  have hSupportIdentity_22 :
      (Function.support fun v ↦ (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v hvImpl ↦ by simp [(minDiscOrdEqVAdd hΔ hc4Impl hc6Impl hvImpl).2.2]
  have finiteDimensionalSubmoduleFrame := supportHeightOneSpectrum x
  have hloc : ∀ v, (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (vAdd v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      posLog (FinitePlace.mk v x) + (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    have hx0 : x ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero 3 hc4Impl) hΔ) (by norm_num)
    rw [logEqMax_3 v hx0]
    have h := minDiscOrdLeMax_2 v hΔ hc4Impl hc6Impl
    have basisInProof_18 := logPos_4 v
    have h' : (minDiscOrd v W : ℝ) + (vAdd v (1728 : F) : ℝ) ≤
        ((max 0 (-vAdd v x) : ℤ) : ℝ) + (minVAdd_2 v W : ℝ) := by
      exact_mod_cast h
    have key := mul_le_mul_of_nonneg_right h' basisInProof_18.le
    linarith [key]
  have hfin : ∑ᶠ v, (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ v, (vAdd v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ v, posLog (FinitePlace.mk v x) +
        ∑ᶠ v, (minVAdd_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    rw [← finsum_add_distrib existsSubmonoidClosure hSqrtLePow_2, ← finsum_add_distrib finiteDimensionalSubmoduleFrame hSupportIdentity_22]
    exact finsum_le_finsum (existsSubmonoidClosure.union hSqrtLePow_2 |>.subset (Function.support_add _ _))
      (finiteDimensionalSubmoduleFrame.union hSupportIdentity_22 |>.subset (Function.support_add _ _)) hloc
  have h1728 : ∑ᶠ v, (vAdd v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 :=
    heightOneSpectrumEqFinrank_6
  have hFinrankIdentity : logHeight₁ x = ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w x) +
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), posLog (FinitePlace.mk v x) := by
    rw [NumberField.logHeight₁_eq]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w ↦ posLog (w x))).symm
  have hExpBound_8 := logLeInfinitePlace W
  rw [← hx] at hExpBound_8
  unfold naiveCurveHeight logMinDisc ht
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [hFinrankIdentity]
  linarith

end Corollaries
