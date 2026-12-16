import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm

set_option autoImplicit false
namespace SiegelOptimalBounds
open SiegelModularVarieties
namespace AbsOfNonnegLeRflCondition
variable {j R b : ℕ} {x y : ℝ}
theorem polynomialInProof (h : x ≤ R) (h0 : 0 ≤ x) : AbsOfNonnegLeRflCondition j R x := subInProof_2 h0 h
theorem evalLePow (hx : AbsOfNonnegLeRflCondition j R x) (hy : AbsOfNonnegLeRflCondition j R y⁻¹) : AbsOfNonnegLeRflCondition (j + 1) R (x / y) := div_eq_mul_inv x y ▸ hx.mul hy
theorem intermediateFieldGt (hx : AbsOfNonnegLeRflCondition j R x) (hy : AbsOfNonnegLeRflCondition j R y) : AbsOfNonnegLeRflCondition (j + 1) R (x - y) :=
  sub_eq_add_neg x y ▸ hx.add (hy.lamInProof_2 (abs_neg y).le)
theorem mulInvRoot (hx : AbsOfNonnegLeRflCondition j R x⁻¹) (hy : AbsOfNonnegLeRflCondition j R y⁻¹) : AbsOfNonnegLeRflCondition (j + 1) R (x * y)⁻¹ := mul_inv x y ▸ hx.mul hy
theorem rootInvPow (hx : AbsOfNonnegLeRflCondition j R x⁻¹) (hb : Le j R b) : AbsOfNonnegLeRflCondition (j + 2) R (x ^ b)⁻¹ := _root_.inv_pow x b ▸ hx.pow hb
theorem rootInvDiv (hy : AbsOfNonnegLeRflCondition j R y) (hx : AbsOfNonnegLeRflCondition j R x⁻¹) : AbsOfNonnegLeRflCondition (j + 1) R (x / y)⁻¹ := _root_.inv_div x y ▸ hy.evalLePow hx
theorem sqrtInProof_2 (h : x ≤ R) : AbsOfNonnegLeRflCondition j R (Real.sqrt x) := subInProof_2 (Real.sqrt_nonneg x)
  (Real.sqrt_le_iff.2 ⟨R.cast_nonneg, h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero R)⟩)
theorem valuationBound_8 (hx : AbsOfNonnegLeRflCondition j R x) (hy : AbsOfNonnegLeRflCondition j R x⁻¹) : AbsOfNonnegLeRflCondition (j + 1) R (Real.log x) := by
  refine (hx.mulIdentityNatAbs.add hy.mulIdentityNatAbs).lamInProof_2 (le_trans ?_ (le_abs_self _))
  have h1 := Real.log_le_self (abs_nonneg x)
  have h2 := Real.log_le_self (abs_nonneg x⁻¹)
  rw [Real.log_abs] at h1 h2
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x⁻¹]⟩
end AbsOfNonnegLeRflCondition
variable {g M R n : ℕ} {x y : ℝ}
theorem xBound_8 (hR : ContainsSpecialLinearImpl R) (h : AbsOfNonnegLeRflCondition 99 R x) : x ≤ E 1 R := xLeAdd (k := 0) hR h
theorem mulLeAdd_6 {k : ℕ} (hR : ContainsSpecialLinearImpl R) (hx : x ≤ E k R) (h0 : 0 ≤ y) (h : AbsOfNonnegLeRflCondition 98 (E k R) y) : x * y ≤ E (k + 1) R :=
  (mul_le_mul_of_nonneg_right hx h0).trans (xLeAdd hR ((AbsOfNonnegLeRflCondition.ofRealIdentity_3 (Le.subInProof_2 le_rfl)).mul h))
theorem minLeR (hx : x⁻¹ ≤ R) (hy : y⁻¹ ≤ R) : (min x y)⁻¹ ≤ R := by
  rcases min_choice x y with h | h <;> rwa [h]
theorem ContainsSpecialLinearImpl.rBound_11 (hR : ContainsSpecialLinearImpl R) : (1 : ℝ)⁻¹ ≤ R := by
  rw [_root_.inv_one]; exact_mod_cast le_trans (by norm_num) hR
theorem xLtPow (h : x ≤ n) : x < 2 ^ n := h.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
theorem sq1Impl {ι : Type} [Fintype ι] (hR : ContainsSpecialLinearImpl R) (h : Fintype.card ι ≤ R) : Fintype.card (ι × ι) ≤ E 1 R :=
  integralBoundEqMin hR (by rw [Fintype.card_prod]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
theorem cardBound_14 (hR : ContainsSpecialLinearImpl R) (h : g ≤ R) : Fintype.card (idealMvPowerSeries_2 g) ≤ E 1 R :=
  integralBoundEqMin hR (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
theorem cardBound_43 (hR : ContainsSpecialLinearImpl R) (h : g ≤ R) : Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ≤ E 1 R :=
  integralBoundEqMin hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
theorem cardBound_143 (hR : ContainsSpecialLinearImpl R) (h : g ≤ R) : Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ≤ E 1 R :=
  integralBoundEqMin hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
theorem aLeAdd_2 {r a : ℕ} (hR : ContainsSpecialLinearImpl R) (h : Le 99 (iteratedTower (99 * r) R) a) : a ≤ iteratedTower (99 * (r + 1)) R := by
  rw [mul_add_one, add_comm, ← addIdentity_19]; exact h (hR.mapDomainEqDegree _)
theorem valuationConditionContainsSpecialLe (h : n ≤ E 1 R) : iteratedTower n R ≤ E 2 R := (monotoneNatOfLeSuccAddBoundLe h R).trans (succPowLePowRightLe _ (rBound 1 R))
theorem containsSpecialLinearLeR (G : ValuationCondition g M R) : ContainsSpecialLinearImpl R ∧ g ≤ R := by
  have h := G.low.trans G.le.1
  refine ⟨le_trans ?_ ((monotoneNatOfLeSuccAddBoundLe (show 2 ≤ 3 by norm_num) _).trans h), (Nat.le_add_right g 8).trans ((xBound _ _).trans h)⟩
  exact (show 65536 = iteratedTower 2 4 by norm_num [iteratedTower]).trans_le (succPowLePowRightLe 2 (by omega))
theorem spanBoundLeExp (G : ValuationCondition g M R) : ∃ c C δ : ℝ, c = 1 / N.polynomialIdentity g ∧ 0 < c ∧ c⁻¹ ≤ R ∧ Base g M c (univFilter_2 g M) ∧
    (∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)) ∧ 0 < C ∧ 0 < δ ∧ C ≤ R ∧ C⁻¹ ≤ R ∧ δ ≤ R ∧ δ⁻¹ ≤ R ∧
    ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c τ → (∃ i, δ ≤ ‖spanBound M τ i‖) ∧ (∀ i, ‖spanBound M τ i‖ ≤ C) ∧
      ∀ T ∈ univFilter_2 g M, ‖∏ i ∈ T, spanBound M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)) := by
  have h1 : (1 : ℝ) ≤ R := inv_one (G := ℝ) ▸ (containsSpecialLinearLeR G).1.rBound_11
  have h2 := (inv_le_one_of_one_le₀ h1).trans h1
  have := N.polynomialIdentityPos g
  exact ⟨_, R, _, rfl, by positivity, by simpa using G.red.2.2, G.base,
    fun τ h => (G.red.1 τ h).imp fun _ => G.red.2.1 _, by positivity, by positivity, le_rfl, h2,
    by rwa [one_div], by simp, G.decay⟩

end SiegelOptimalBounds
