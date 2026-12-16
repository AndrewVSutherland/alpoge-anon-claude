import P.TranscendenceValuations.ProjectiveLineMaps.ExpBound

set_option autoImplicit false

noncomputable section
namespace ProjectiveLineDynamics.SchemeSettingImpl
open Finset Real NumberField Height Module Filter

variable {F : Type} [Field F] [NumberField F] {r m : ℕ}

open Classical in
def infinitePlaceMult_7 (z : Fin (m + 3) → F) (a : InfinitePlace F → Fin m → Fin (m + 3))
    (b : FinitePlace F → Fin m → Fin (m + 3)) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * log (v (∏ k, (z (vEqAlgebraicIndependent k) - z (a v k)))⁻¹) +
    ∑ᶠ w : FinitePlace F, (log (w (∏ k, (z (vEqAlgebraicIndependent k) - z (b w k)))⁻¹) -
      if ∃ k, w (z (vEqAlgebraicIndependent k) - z (b w k)) ≠ 1 then log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

theorem logLeMax_2 (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ |log (w x)| := by
  have hvImpl : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  obtain ⟨e, he⟩ : ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ e :=
    ⟨(WithZero.unzero hvImpl).toAdd, by
      rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvImpl,
        NNReal.coe_zpow, NNReal.coe_natCast]⟩
  have he0 : e ≠ 0 := fun h0 => h (by rw [he, h0, zpow_zero])
  have h1 : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs he0
  rw [he, log_zpow, abs_mul, abs_of_nonneg (log_natCast_nonneg _)]
  exact le_mul_of_one_le_left (log_natCast_nonneg _) h1

theorem oneIdentity_293 {ι : Type} [Finite ι] (x : ι → F) :
    ∀ᶠ w : FinitePlace F in cofinite, ∀ i, x i ≠ 0 → w (x i) = 1 := by
  refine eventually_all.2 fun i => ?_
  by_cases h : x i = 0
  · exact .of_forall fun _ h' => absurd h h'
  · exact (eventually_cofinite.2 (FinitePlace.hasFiniteMulSupport h)).mono fun _ hw _ => hw

theorem heightEqInfinitePlace {ι : Type} [Finite ι] [Nonempty ι] {x : ι → F} (hx : ∀ i, x i ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w ∉ S, ∀ i, w (x i) = 1) :
    logHeight x = ∑ v : InfinitePlace F, v.mult * log (⨆ i, v (x i)) + ∑ w ∈ S, log (⨆ i, w (x i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinf : ∀ v : InfinitePlace F, 0 < ⨆ i, v (x i) := fun v =>
    (v.pos_iff.2 (hx i₀)).trans_le (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i₀)
  have hfin : ∀ w : FinitePlace F, 0 < ⨆ i, w (x i) := fun w =>
    (FinitePlace.pos_iff.2 (hx i₀)).trans_le (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) i₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq fun h => hx i₀ (congrFun h i₀),
    finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
    log_mul (prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hinf v).ne') (prod_ne_zero_iff.2 fun w _ => (hfin w).ne'),
    log_prod (fun v _ => pow_ne_zero _ (hinf v).ne'), log_prod (fun w _ => (hfin w).ne')]
  · simp only [log_pow]
  · intro w hw
    by_contra hwS
    exact hw (by simp [hS w hwS])

variable {y : Fin (m + 3) → F} (hy : Function.Injective y)
include hy

omit [NumberField F] in
theorem logBound_615 (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue F ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hvImpl : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ p : Fin m → Fin (m + 3), (∀ k, p k < vEqAlgebraicIndependent k ∧ mvPolynomialGtBit y (vEqAlgebraicIndependent k) - mvPolynomialGtBit y (p k) ≠ 0) ∧
      ∀ c : ℝ, (c ≤ 0 ∨ ∃ k, c ≤ |log (v (mvPolynomialGtBit y (vEqAlgebraicIndependent k) - mvPolynomialGtBit y (p k)))|) →
        (r - 1) * log (⨆ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), v (inlInr_61 y τ)) ≤
          3 * log (⨆ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), v (ioiInl_2 y τ)) + (r - 1) * log (v (expBound y)) +
            (r - 1) * (log (v (∏ k, (mvPolynomialGtBit y (vEqAlgebraicIndependent k) - mvPolynomialGtBit y (p k)))⁻¹) - c) + 32 * r ^ 4 * κ := by
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨p, τ₀, hp, h⟩ := logBound_442 hy hr τ₁ v hκ hvImpl
  have hNeInProof : ∀ k, mvPolynomialGtBit y (vEqAlgebraicIndependent k) - mvPolynomialGtBit y (p k) ≠ 0 := fun k =>
    subNeZero_9 hy (Fin.succ_ne_zero k.succ.succ) (hp k).1 (hp k).2.ne'
  refine ⟨p, fun k => ⟨(hp k).2, hNeInProof k⟩, fun c hc => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_eq_ciSup_of_finite (f := fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => v (inlInr_61 y τ))
  have h0 := log_le_log (v.pos (ioiInlNeZero hy τ₀))
    (le_ciSup (f := fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => v (ioiInl_2 y τ)) (Finite.bddAbove_range _) τ₀)
  rw [← hτ, map_inv₀, log_inv, map_prod, log_prod fun k _ => v.ne_zero (hNeInProof k)]
  linarith [h τ c hc]

theorem addNeLogHeight (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    ∃ (a : InfinitePlace F → Fin m → Fin (m + 3)) (b : FinitePlace F → Fin m → Fin (m + 3)),
      (∀ v k, a v k < vEqAlgebraicIndependent k ∧ mvPolynomialGtBit y (vEqAlgebraicIndependent k) - mvPolynomialGtBit y (a v k) ≠ 0) ∧
      (∀ w k, b w k < vEqAlgebraicIndependent k ∧ mvPolynomialGtBit y (vEqAlgebraicIndependent k) - mvPolynomialGtBit y (b w k) ≠ 0) ∧
      (r - 1) * logHeight (inlInr_61 (r := r) y) ≤ 3 * logHeight (ioiInl_2 (r := r) y) + (r - 1) * infinitePlaceMult_7 (mvPolynomialGtBit y) a b +
        finrank ℚ F * (32 * r ^ 4) := by
  classical
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  choose a ha hA using fun v : InfinitePlace F => logBound_615 hy hr τ₁ v.1 zero_le_one fun s t => by
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 := le_max_left (v.1 s) (v.1 t)
    have h3 := le_max_right (v.1 s) (v.1 t)
    nlinarith [v.1.add_le s t, v.1.nonneg s]
  choose b hb hB using fun w : FinitePlace F => logBound_615 hy hr τ₁ w.1 le_rfl fun s t => by
    rw [exp_zero, one_mul]
    exact w.add_le s t
  refine ⟨a, b, ha, hb, ?_⟩
  have logHeightLeFinrank := eventually_cofinite.1 (((oneIdentity_293 (inlInr_61 (r := r) y)).and (oneIdentity_293 (ioiInl_2 (r := r) y))).and
    ((oneIdentity_293 fun _ : Unit => expBound y).and
      (oneIdentity_293 fun q : Fin (m + 3) × Fin (m + 3) => mvPolynomialGtBit y q.1 - mvPolynomialGtBit y q.2)))
  set S := logHeightLeFinrank.toFinset with hSdef
  have hS := fun w (hw : w ∉ S) => not_not.1 (logHeightLeFinrank.mem_toFinset.not.1 hw)
  have hM := heightEqInfinitePlace (inlInrNeZero_2 hy (r := r)) S fun w hw τ => (hS w hw).1.1 τ (inlInrNeZero_2 hy τ)
  have hH := heightEqInfinitePlace (ioiInlNeZero hy (r := r)) S fun w hw τ => (hS w hw).1.2 τ (ioiInlNeZero hy τ)
  have hξ := heightEqInfinitePlace (x := fun _ : Unit => expBound y) (fun _ => expBoundNeZero_2 hy) S
    fun w hw u => (hS w hw).2.1 u (expBoundNeZero_2 hy)
  rw [logHeight_eq_zero_of_subsingleton] at hξ
  simp only [ciSup_const] at hξ
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 := sum_le_sum fun (v : InfinitePlace F) (_ : v ∈ univ) =>
    mul_le_mul_of_nonneg_left (hA v 0 (.inl le_rfl)) (Nat.cast_nonneg v.mult)
  have h2 := sum_le_sum fun (w : FinitePlace F) (_ : w ∈ S) => hB w
    (if ∃ k, w (mvPolynomialGtBit y (vEqAlgebraicIndependent k) - mvPolynomialGtBit y (b w k)) ≠ 1 then log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) (by
      split_ifs with h
      · obtain ⟨k, hk⟩ := h
        exact .inr ⟨k, logLeMax_2 w (hb w k).2 hk⟩
      · exact .inl le_rfl)
  rw [infinitePlaceMult_7, finsum_eq_sum_of_support_subset _ (s := S) fun w hw => by
    by_contra hwS
    have hu := fun k => (hS w hwS).2.2 (vEqAlgebraicIndependent k, b w k) (hb w k).2
    exact hw (by simp [map_prod, hu]), hM, hH, ← hd]
  simp only [← InfinitePlace.coe_apply, ← FinitePlace.coe_apply, sub_zero, mul_one, mul_zero, add_zero, mul_add,
    mul_left_comm (InfinitePlace.mult _ : ℝ), sum_add_distrib, ← mul_sum, ← sum_mul] at h1 h2
  have h3 := congrArg (((r : ℝ) - 1) * ·) hξ
  simp only [mul_add, mul_zero] at h3 ⊢
  linarith

theorem logHeightBound_27 (hr : 2 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin m) :
    logHeight₁ (mvPolynomialGtBit y (vEqAlgebraicIndependent k)) ≤ logHeight (inlInr_61 (r := r) y) := by
  obtain ⟨s, t, hst⟩ : ∃ s t : Fin r, s ≠ t := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hf : Function.Injective (![.inl s, .inr s, .inl t, .inr t] : Fin 4 → Fin r ⊕ Fin r) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hg : Function.Injective (![vEqAlgebraicIndependent k, 1, 2, 0] : Fin 4 → Fin (m + 3)) := by
    have hvImpl : Fin.val ∘ (![vEqAlgebraicIndependent k, 1, 2, 0] : Fin 4 → Fin (m + 3)) = ![k.val + 3, 1, 2, 0] := by
      funext i
      fin_cases i
      exacts [rfl, Fin.val_one _, Fin.val_two, rfl]
    refine .of_comp (f := Fin.val) (hvImpl ▸ fun i j h => ?_)
    fin_cases i <;> fin_cases j <;> first | rfl | simp at h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (τ₁.injective.comp hf) hg
  set τ := τ₁.trans σ with hτ
  have e0 : τ (.inl s) = vEqAlgebraicIndependent k := hσ 0
  have e1 : τ (.inr s) = 1 := hσ 1
  have e2 : τ (.inl t) = 2 := hσ 2
  have e3Impl : τ (.inr t) = 0 := hσ 3
  clear_value τ
  set τ' := (Equiv.swap (.inr s) (.inr t)).trans τ with hτ'
  have hq : inlInr_61 y τ / inlInr_61 y τ' = mvPolynomialGtBit y (vEqAlgebraicIndependent k) := by
    rw [inlInr_61, inlInr_61, ← prod_div_distrib, Fintype.prod_eq_mul s t hst fun x hx => ?_]
    · simp only [hτ', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr, e0, e1, e2, e3Impl]
      rw [mvPolynomialGtBit, div_mul_div_comm]
    · simp only [hτ', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne hx.1) (Sum.inr_injective.ne hx.2)]
      exact div_self (inlNeZero hy τ x)
  have h : ![inlInr_61 y τ / inlInr_61 y τ', 1] = (inlInr_61 y τ')⁻¹ • (inlInr_61 y ∘ ![τ, τ']) := by
    funext j
    fin_cases j
    · simp [div_eq_inv_mul]
    · simp [inlInrNeZero_2 hy τ']
  rw [← hq, logHeight₁_eq_logHeight, h, logHeight_smul_eq_logHeight _ (inv_ne_zero (inlInrNeZero_2 hy τ'))]
  exact logHeight_comp_le _ _

end ProjectiveLineDynamics.SchemeSettingImpl
