import P.EffectiveAbelianVarieties.ComputableUniformBounds.RootInfinitePlace

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix

theorem isAlgebraicInProof_15 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a, c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem cardEqSym (h : subringMvPolynomial Ω) : ∃ c : toLexInProof ν 2 → ℂ,
    (∀ x, Fintype.card (toLexInProof ν 2) * intermediateFieldInProof Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * valuationIdentity_4 2 Ω x b) ∧
      ∀ b, c b * intermediateFieldInProof Ω (mvPolynomialEqAeval b) = ∑ d : toLexInProof ν 2,
        ex (-2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity (up d))) * (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * intermediateFieldInProof Ω (mvPolynomialEqAeval d) ^ 4) := by
  have differentiableAtGtTop : OpensDifferentiableAtToMulData Ω 1 fun x => intermediateFieldInProof Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using addGt_49 h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using intermediateFieldIdentity_5 (m := 2) h even_two differentiableAtGtTop fun l => funext fun x => by
    rw [algebraicIndependentEqZero, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, addEqSym_2 h, ← mulEqPow,
      ← addEqMul, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← mulEqPow_3, ← addEqMul,
      mulOneMulRightCancelEq (t := 0) (2 * (l.1 ⬝ᵥ l.2)), oneIdentity, one_mul]
    rw [symIdentity, symIdentity_3]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (sumEqCard_2 (m := 2) (F := fun x => intermediateFieldInProof Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => valuationIdentityEqIntermediate h x b ▸ congrFun (hc b) x))
  · simpa [P, S, algebraicIndependentEqZero, symEqZero, oneIdentity, wittVectorIdentity] using (congrFun (hc b) 0).symm

theorem isAlgebraicIntermediateField_8 (h : subringMvPolynomial Ω) {κ : ℂ} (infinitePlaceInProof : κ ≠ 0) (alg : ∀ d : toLexInProof ν 2, IsAlgebraic ℚ (intermediateFieldInProof Ω (mvPolynomialEqAeval d) / κ))
    (odd : ∀ b : toLexInProof ν 2, intermediateFieldInProof Ω (mvPolynomialEqAeval b) = 0 → ∀ x, valuationIdentity_4 2 Ω (-x) b = -valuationIdentity_4 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : toLexInProof ν M) : IsAlgebraic ℚ (intermediateFieldInProof_3 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := cardEqSym h
  have card : (Fintype.card (toLexInProof ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * intermediateFieldInProof Ω (mvPolynomialEqAeval b) / κ ^ 4 / (intermediateFieldInProof Ω (mvPolynomialEqAeval b) / κ) / ((2 * Fintype.card (toLexInProof ν 2) : ℕ) : ℂ)
  have mulIdentity_241 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * ex (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by simpa using isAlgebraicSym (finiteDimensionalNeIsIntegral_2 b) (isRatInProof_2 (up d)) (-2))
        (IsAlgebraic.mul (by simpa using isAlgebraicInProof_12 ((up d).1 ⬝ᵥ (up d).2 : ℤ)) ((alg d).pow 4))
    · rw [← mulEqPow_3]
      simpa using isAlgebraicInProof_12 (n * (1 / M ^ (2 : ℕ)))
  refine isAlgebraicInProof_15 (α := toLexInProof ν 2 ⊕ toLexInProof ν 2) (y := fun r => intermediateFieldInProof_3 M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using valuationIdentityEqPow h M₀ hM ((2 : ℤ) • up r)
  choose n₂ r₂ h₂ using valuationIdentityEqPow h M₀ hM ((-2 : ℤ) • up r)
  rw [nNeValuation, symEq, smul_comm, ← wittVectorIdentity] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • mvPolynomialEqAeval r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • mvPolynomialEqAeval r))
  rw [smul_neg, intermediateFieldIdentity_6] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * ex (1 / M ^ 2) ^ n₁ b) fun b => c' b * ex (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => mulIdentity_241 b _) fun b => mulIdentity_241 b _, ?_⟩
  have e : (intermediateFieldInProof_3 M Ω r / κ) ^ 4 = (Fintype.card (toLexInProof ν 2) * intermediateFieldInProof Ω (mvPolynomialEqAeval r) ^ 4 + Fintype.card (toLexInProof ν 2) * intermediateFieldInProof Ω (mvPolynomialEqAeval r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (toLexInProof ν 2))) := by
    rw [intermediateFieldInProof_3]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : intermediateFieldInProof Ω (mvPolynomialEqAeval b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem siegelGtMul [Finite ν] {τ : ℂ} (h : 0 < τ.im) : subringMvPolynomial (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem univIdentity_9 {τ : ℂ} (h : 0 < τ.im) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : V ν, intermediateFieldInProof (diagonal fun _ => τ) a =
    c * ∏ i, intermediateFieldInProof (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := siegelGtMul (ν := Unit) h
  have h₂ := siegelGtMul (ν := ν) h
  let T : ν → V ν →ₗ[ℝ] V Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, sym (T i a) (T i b) = sym a b := fun a b => by simp [T, sym, dotProduct]
  obtain ⟨c, hc⟩ := h₂.isomorphicImpl (OpensDifferentiableAtToMulData.inlMemInr h₂ (k := 1) (fun _ => h₁) (fun _ => h₁.differentiableAtGtTop) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by ext; simp [T, mapsToIdentity, ofRealIdentity, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (weierstrassPIdentity l) = weierstrassPIdentity (fun _ => l.1 i, fun _ => l.2 i) := fun i => rfl
      simp only [algebraicIndependentEqZero, map_add, e, addEqSym_2 h₁, ← mulEqPow, ← addEqMul, Finset.prod_mul_distrib, ← sumEqProd,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (weierstrassPIdentity l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.intermediateFieldNeZero_2
  have c₀ : c ≠ 0 := left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end ExplicitAbelianVarieties
