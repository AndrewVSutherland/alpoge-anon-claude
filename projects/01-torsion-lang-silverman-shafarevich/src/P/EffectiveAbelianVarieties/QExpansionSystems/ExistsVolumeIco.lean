import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.HasDerivAtGtInr
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FieldIdentity
import P.EffectiveAbelianVarieties.QExpansionSystems.VolumeEqZero

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem intermediateFieldIdentity_30 (h : subringMvPolynomial Ω) (a : V (Fin g)) (b : toLexInProof (Fin g) M) :
    expInProof_2 M Ω (mapsToIdentity Ω a) b = ex (-(ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) * phaseInProof_2 b * algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) a := by
  have e := congrFun (inrIdentity_4 (P := (Ω, mapsToIdentity Ω a)) h b) (.inl (.inl true))
  simp only [inlIsRight, elimInProof_22, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, inlInrTerm,
    inlInr_13, one_mul] at e
  rw [e, intermediateFieldEqTerm h.1, mul_mul_mul_comm, ← addEqMul_2, neg_add_cancel, oneIdentity_14, one_mul]

theorem dNeValuationIdentity (h : subringMvPolynomial Ω) (a : V (Fin g)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ b : toLexInProof (Fin g) M, expInProof_2 M Ω (mapsToIdentity Ω a) b = d * phaseInProof_2 b * valuationIdentity_4 M Ω a b := by
  exact ⟨_, valueNeZero_7 _, fun b => by rw [intermediateFieldIdentity_30 h, valuationIdentityEqIntermediate h]⟩

theorem differentiableGt (h : subringMvPolynomial Ω) (b : toLexInProof (Fin g) M) :
    Differentiable ℂ fun z => expInProof_2 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.differentiableAtGtTop.algebraicIndependentEqZero h (mvPolynomialEqAeval b)
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have e : (fun z => expInProof_2 M Ω z b) = fun z => phaseInProof_2 b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, intermediateFieldIdentity_30 h, f₂, ofReal_one, one_mul, mul_mul_mul_comm, ← addEqMul_2, neg_add_cancel,
      oneIdentity_14, one_mul]
  rw [e]
  exact f₁.const_mul _

theorem valueNeZero_85 (h : subringMvPolynomial Ω) (b : toLexInProof (Fin g) M) : (fun z => expInProof_2 M Ω z b) ≠ 0 := by
  refine fun e => h.intermediateFieldNeZero_2 (funext fun a => ?_)
  have e₁ := congrFun e (mapsToIdentity Ω (a - mvPolynomialEqAeval b))
  rw [intermediateFieldIdentity_30 h, algebraicIndependentEqZero, sub_add_cancel] at e₁
  simpa [phaseInProof_2, valueNeZero_7] using e₁

private theorem intermediateFieldIdentity_67 (h : subringMvPolynomial Ω) (hM : M ≠ 0) {a a' : V (Fin g)} {c : ℂ}
    (e : valuationIdentity_4 M Ω a = c • valuationIdentity_4 M Ω a') (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    algebraicIndependentEqZero 1 (nNeValuation M u) (intermediateFieldInProof Ω) a = c * algebraicIndependentEqZero 1 (nNeValuation M u) (intermediateFieldInProof Ω) a' := by
  have : NeZero M := ⟨hM⟩
  obtain ⟨r, hr⟩ := polynomialIdentity (m := M) u
  obtain ⟨v, hvImpl⟩ := hr 0
  have e₀ : up (0 : toLexInProof (Fin g) M) = 0 := by ext <;> simp [up]
  rw [e₀, zero_add, zero_add] at hvImpl
  have e₁ : nNeValuation M u = mvPolynomialEqAeval r + weierstrassPIdentity v := by
    rw [nNeValuation, hvImpl, addIdentity_8, symEq, smul_add, wittVectorIdentity, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hM)]
  have e₂ := symIdentity_6 1 (mvPolynomialEqAeval r) (weierstrassPIdentity v) (intermediateFieldInProof Ω)
  rw [h.intermediateFieldIdentity_2, symEq_3] at e₂
  have e₃ := congrFun e r
  rw [Pi.smul_apply, valuationIdentityEqIntermediate h, valuationIdentityEqIntermediate h, smul_eq_mul] at e₃
  have e₄ := congrFun e₂ a
  have e₅ := congrFun e₂ a'
  simp only [Pi.smul_apply, smul_eq_mul] at e₄ e₅
  rw [e₁]
  refine mul_left_cancel₀ (valueNeZero ((1 : ℝ) * sym (weierstrassPIdentity v) (mvPolynomialEqAeval r))) ?_
  rw [mul_left_comm, ← e₄, ← e₅, e₃, mul_left_comm]

theorem subIdentity_102 (h : subringMvPolynomial Ω) (hM : M ≠ 0) (h₂ : Even M) {a a' : V (Fin g)} {c : ℂ}
    (e : valuationIdentity_4 M Ω a = c • valuationIdentity_4 M Ω a') : ∃ l, a - a' = (M : ℝ) • weierstrassPIdentity l := by
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨j, hj⟩ := h₂
  have mulMemOfReal (u) (t : toLexInProof (Fin g) 2) : nNeValuation M (u + (j : ℤ) • up t) = nNeValuation M u + mvPolynomialEqAeval t := by
    rw [nNeValuation, nNeValuation, addIdentity_8, symEq, smul_add, wittVectorIdentity, smul_smul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ M₀, hj]
    push_cast
    ring
  have zero : nNeValuation M (0 : (Fin g → ℤ) × (Fin g → ℤ)) = 0 := by rw [nNeValuation, valueEqZero_40, smul_zero]
  obtain ⟨m, hm⟩ := h.injectiveInlIdentity (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun t => by
    have e₁ := intermediateFieldIdentity_67 h hM e (0 + (j : ℤ) • up t)
    rw [mulMemOfReal, zero, zero_add] at e₁
    simpa only [ThetaCharacteristics.K.inlIdentity, Nat.cast_ofNat, smul_inv_smul₀ (two_ne_zero' ℝ), Pi.smul_apply, smul_eq_mul] using e₁)
  have ha : a = a' + weierstrassPIdentity ((2 : ℤ) • m) := by
    rw [inv_smul_eq_iff₀ two_ne_zero, smul_add, smul_inv_smul₀ two_ne_zero] at hm
    rw [hm, symEq, Int.cast_ofNat]
  set l := (2 : ℤ) • m with hl
  have phase (u) : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (weierstrassPIdentity l) a' : ℝ)) *
      ex ((2 * sym (nNeValuation M u) (weierstrassPIdentity l) : ℝ) : ℂ) = c := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (valuationIdentityNeZero h even_two two_ne_zero (a' + nNeValuation M u))
    have e₁ := intermediateFieldIdentity_67 h hM e (u + (j : ℤ) • up t)
    rw [mulMemOfReal, ha, intermediateFieldEqSym h] at e₁
    have n₁ : algebraicIndependentEqZero 1 (nNeValuation M u + mvPolynomialEqAeval t) (intermediateFieldInProof Ω) a' ≠ 0 := by
      rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, add_assoc] at ht
      exact mul_ne_zero (valueNeZero _) (right_ne_zero_of_mul ht)
    have e₂ : sym (mvPolynomialEqAeval t) (weierstrassPIdentity l) = sym (weierstrassPIdentity (up t)) (weierstrassPIdentity m) := by
      rw [hl, symEq, wittVectorIdentity, symIdentity, symIdentity_3]
      push_cast
      ring
    rw [← mul_right_cancel₀ n₁ e₁, symIdentity_8, e₂, symEqSub]
    congr 1
    refine (mulOneMulRightCancelEq ((up t).1 ⬝ᵥ m.2 - (up t).2 ⬝ᵥ m.1) ?_).symm
    push_cast
    ring
  have int (u) : ∃ k : ℤ, sym (weierstrassPIdentity u) (weierstrassPIdentity l) = M * k := by
    have e₁ := (phase u).trans (phase 0).symm
    rw [zero, symIdentity_17 (weierstrassPIdentity l) 0, symEqZero, neg_zero, mul_zero, ofReal_zero, oneIdentity,
      mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (valueNeZero _))] at e₁
    obtain ⟨k, hk⟩ := rEqK e₁
    rw [nNeValuation, symIdentity, inv_mul_eq_iff_eq_mul₀ M₀] at hk
    exact ⟨k, hk⟩
  choose k₂ hk₂ using fun i => int (Pi.single i 1, 0)
  choose k₁ hk₁ using fun i => int (0, Pi.single i 1)
  refine ⟨(-k₁, k₂), ?_⟩
  rw [ha, add_sub_cancel_left]
  ext i
  · have := hk₁ i
    rw [singleIdentity_53] at this
    simp [sym, weierstrassPIdentity] at this ⊢
    linarith
  · have := hk₂ i
    rw [singleIdentity_30] at this
    simpa [sym, weierstrassPIdentity] using this

theorem existsVolumeIco (h : SiegelImpl Ω) (hM : M ≠ 0) (h₂ : Even M) (b : CharZeroDerivationRankGermData g M) :
    ∃ Z : Set (Fin g → ℂ), MeasureTheory.volume Z = 0 ∧ (∀ z ∉ Z, expInProof_2 M Ω z b ≠ 0) ∧
      ∀ p q p' q' : Fin g → ℝ, (∀ j, p j ∈ Set.Ico (0 : ℝ) M ∧ q j ∈ Set.Ico (0 : ℝ) M) →
        (∀ j, p' j ∈ Set.Ico (0 : ℝ) M ∧ q' j ∈ Set.Ico (0 : ℝ) M) → ∀ z ∉ Z, ∀ z' ∉ Z,
          z = (fun j => (p j : ℂ)) + Ω *ᵥ (fun j => (q j : ℂ)) → z' = (fun j => (p' j : ℂ)) + Ω *ᵥ (fun j => (q' j : ℂ)) →
          z ≠ z' → ∃ c, expInProof_2 M Ω z c / expInProof_2 M Ω z b ≠
            expInProof_2 M Ω z' c / expInProof_2 M Ω z' b := by
  refine ⟨_, volumeEqZero (differentiableGt (M := M) h b) (valueNeZero_85 h b),
    fun _ hz => hz, fun p q p' q' hp hp' z hz z' hz' ez hBp ne => ?_⟩
  by_contra hc
  push Not at hc
  have hZEqAddComm : z = mapsToIdentity Ω (q, p) := ez.trans (add_comm _ _)
  have hAddCommIdentity_3 : z' = mapsToIdentity Ω (q', p') := hBp.trans (add_comm _ _)
  obtain ⟨d, d₀, hd⟩ := dNeValuationIdentity (M := M) h (q, p)
  obtain ⟨d', -, hd'⟩ := dNeValuationIdentity (M := M) h (q', p')
  rw [← hZEqAddComm] at hd
  rw [← hAddCommIdentity_3] at hd'
  obtain ⟨l, hl⟩ := subIdentity_102 h hM h₂ (a := (q, p)) (a' := (q', p'))
    (c := d' * expInProof_2 M Ω z b / (d * expInProof_2 M Ω z' b)) (funext fun c => by
      have e := hc c
      have n₁ : expInProof_2 M Ω z b ≠ 0 := hz
      have n₂ : expInProof_2 M Ω z' b ≠ 0 := hz'
      have n₃ : phaseInProof_2 c ≠ 0 := valueNeZero_7 _
      rw [div_eq_div_iff n₁ n₂, hd c, hd' c] at e
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero d₀ n₂)]
      exact mul_left_cancel₀ n₃ (by linear_combination e))
  have key {x y : ℝ} {k : ℤ} (hx : x ∈ Set.Ico (0 : ℝ) M) (hy : y ∈ Set.Ico (0 : ℝ) M) (e : x - y = M * k) :
      x = y := by
    have M₀ : (0 : ℝ) < M := hx.1.trans_lt hx.2
    have k₁ : (k : ℝ) < 1 := lt_of_mul_lt_mul_left (by linarith [hx.2, hy.1]) M₀.le
    have k₂ : (-1 : ℝ) < k := lt_of_mul_lt_mul_left (by linarith [hx.1, hy.2]) M₀.le
    have k₀ : k = 0 := by
      have : k < 1 := by exact_mod_cast k₁
      have : -1 < k := by exact_mod_cast k₂
      omega
    simpa [k₀, sub_eq_zero] using e
  have e₁ : q = q' := funext fun i => key (hp i).2 (hp' i).2 (congrFun (congrArg Prod.fst hl) i)
  have e₂ : p = p' := funext fun i => key (hp i).1 (hp' i).1 (congrFun (congrArg Prod.snd hl) i)
  exact ne (by rw [ez, hBp, e₁, e₂])

end ExplicitAbelianVarieties
