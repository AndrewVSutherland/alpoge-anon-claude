import P.EffectiveAbelianVarieties.ComputableUniformBounds.PeriodEven

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix Height

theorem logHeightIdentity_2 {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem mulEqPow_3 (n : ℤ) (t : ℂ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem valuationIdentityEqPow {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} (h : subringMvPolynomial Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : toLexInProof ν N) :
    ∃ (n : ℤ) (r : toLexInProof ν M), valuationIdentity_4 N Ω (nNeValuation M l) b = ex (1 / M ^ 2) ^ n * intermediateFieldInProof_3 M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, mvPolynomialEqAeval b = (M : ℝ)⁻¹ • weierstrassPIdentity u := ⟨(j : ℤ) • up b, by
    rw [wittVectorIdentity, symEq, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := polynomialIdentity (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : toLexInProof ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : nNeValuation M l + mvPolynomialEqAeval b = mvPolynomialEqAeval r + weierstrassPIdentity q := by
    rw [nNeValuation, hu, ← smul_add, ← addIdentity_8, hq, addIdentity_8, symEq, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← wittVectorIdentity]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (up r).2 - q.2 ⬝ᵥ (up r).1), r, ?_⟩
  rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, e, addEqSym_2 h, ← mulEqPow, ← addEqMul, ← mul_assoc, ← addEqMul, ← mulEqPow_3, intermediateFieldInProof_3]
  congr 2
  rw [hu, wittVectorIdentity r, nNeValuation, symIdentity, symIdentity_3, symIdentity_3, symEqSub, symEqSub]
  push_cast
  field_simp
  ring

theorem rootInfinitePlace : NumberFieldValuationIdentity := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := z.addSubgroupInProof_4
  choose n r hr using valuationIdentityEqPow z.pNeEval M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← mulEqPow_3, mulOneMulRightCancelEq (t := 0) 1 (by push_cast; field_simp; ring),
      oneIdentity])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, infinitePlaceInProof, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (logHeightIdentity_2 fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end ExplicitAbelianVarieties
