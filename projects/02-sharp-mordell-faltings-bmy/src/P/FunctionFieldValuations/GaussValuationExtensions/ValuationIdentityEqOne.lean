import P.FunctionFieldValuations.GaussValuationExtensions.AddIdentity

noncomputable section
namespace Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
open AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [submoduleInProof_4 k F]
variable {E : Dv k F} {y₀ y₁ : F}

theorem transcendentalInProof_26 (y0Impl : y₀ ≠ 0) (mvPolynomialCondInr : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P))
    (hE : 0 < E.degree) : Transcendental k (y₁ / y₀) := by
  rw [transcendentalIffRange]
  rintro ⟨c, hc⟩
  have e : y₁ = algebraMap k F c * y₀ := by rw [hc, div_mul_cancel₀ _ y0Impl]
  have h : ∀ P : valuationSubringInProof k F, P.1 y₀ = WithZero.exp (E P) := fun P => by
    rcases mvPolynomialCondInr P with h | h
    · exact h
    · rcases eq_or_ne c 0 with rfl | c0
      · simp only [e, map_zero, zero_mul] at h; exact absurd h.symm WithZero.exp_ne_zero
      · rwa [e, map_mul, P.2.2 c c0, one_mul] at h
  have d : natDegreeBound k y₀ = -E := Finsupp.ext fun P => by rw [valuationIdentityIdentity_3, orderEqZero (h P), Finsupp.neg_apply]
  have := pderivLeTotalDegree (k := k) y₀
  rw [d, map_neg] at this
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem subEqAlgebraMap (y0Impl : y₀ ≠ 0) (a : k) : y₁ - a • y₀ = y₀ * (y₁ / y₀ - algebraMap k F a) := by
  rw [Algebra.smul_def]; field_simp

theorem subEqWithZero_3 (hy₀ : y₀ ∈ pImpl E) {P : valuationSubringInProof k F} (h : P.1 y₀ ≠ WithZero.exp (E P))
    (h1 : P.1 y₁ = WithZero.exp (E P)) (a : k) : P.1 (y₁ - a • y₀) = WithZero.exp (E P) := by
  rw [← h1]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [sub_sub_cancel_left, Valuation.map_neg, Algebra.smul_def, map_mul, h1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (algebraMapLeOne P a)) (lt_of_le_of_ne (withZeroIff.1 hy₀ P) h)

theorem mulLeDim (hy₀ : y₀ ∈ pImpl E) (y0Impl : y₀ ≠ 0)
    (mvPolynomialCondInr : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) (hg : Transcendental k (y₁ / y₀))
    {a : k} (mulBoundInProof : ∀ P : valuationSubringInProof k F, P.1 (y₁ / y₀ - algebraMap k F a) < 1 → P.valuationIdentity (y₁ / y₀ - algebraMap k F a) = 1)
    (P : valuationSubringInProof k F) : P.valuationIdentity (y₁ - a • y₀) + E P ≤ 1 := by
  have ga : y₁ / y₀ - algebraMap k F a ≠ 0 := fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  by_cases h : P.1 y₀ = WithZero.exp (E P)
  · rw [subEqAlgebraMap y0Impl, P.orderIdentity_2 y0Impl ga, orderEqZero h]
    by_cases h' : P.1 (y₁ / y₀ - algebraMap k F a) < 1
    · rw [mulBoundInProof P h']; omega
    · have := (P.valuationIdentityPos ga).not.2 h'; omega
  · rw [orderEqZero (subEqWithZero_3 hy₀ h ((mvPolynomialCondInr P).resolve_left h) a)]; omega

theorem subEqWithZero (hy₀ : y₀ ∈ pImpl E) (hy₁ : y₁ ∈ pImpl E) (y0Impl : y₀ ≠ 0)
    (mvPolynomialCondInr : ∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) {α β : k} (hαβ : α ≠ β)
    (P : valuationSubringInProof k F) : P.1 (y₁ - α • y₀) = WithZero.exp (E P) ∨ P.1 (y₁ - β • y₀) = WithZero.exp (E P) := by
  by_cases h : P.1 y₀ = WithZero.exp (E P)
  · have g1 : P.1 (y₁ / y₀) ≤ 1 := by
      rw [map_div₀, h, div_le_one₀ WithZero.exp_pos]; exact withZeroIff.1 hy₁ P
    have w1Impl : ∀ a : k, P.1 (y₁ / y₀ - algebraMap k F a) ≤ 1 := fun a => Valuation.map_sub_le _ g1 (algebraMapLeOne P a)
    rw [subEqAlgebraMap y0Impl, subEqAlgebraMap y0Impl, map_mul, map_mul, h]
    by_contra c
    simp only [not_or] at c
    have l : ∀ a : k, P.1 (y₁ / y₀ - algebraMap k F a) ≠ 1 → P.1 (y₁ / y₀ - algebraMap k F a) < 1 :=
      fun a h' => lt_of_le_of_ne (w1Impl a) h'
    have lα := l α fun e => c.1 (by rw [e, mul_one])
    have hCardIdentity_47 := l β fun e => c.2 (by rw [e, mul_one])
    have := Valuation.map_sub_lt _ hCardIdentity_47 lα
    rw [sub_sub_sub_cancel_left, ← map_sub, P.2.2 _ (sub_ne_zero.2 hαβ)] at this
    exact lt_irrefl _ this
  · exact .inl (subEqWithZero_3 hy₀ h ((mvPolynomialCondInr P).resolve_left h) α)

section matrixNeZero
variable {P : valuationSubringInProof k F} {τ : F} (hτ : P.1 τ = WithZero.exp (E P))
  (j₀ : P.1 (y₀ - τ) ≤ WithZero.exp (E P - 2)) (j₁ : P.1 (y₁ - τ * (1 + P.u)) ≤ WithZero.exp (E P - 2))
include hτ j₀ j₁

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem algebraMapLeWithZero (a : k) : P.1 (y₁ - a • y₀ - algebraMap k F (1 - a) * τ) ≤ WithZero.exp (E P - 1) := by
  have le : WithZero.exp (E P - 2) ≤ WithZero.exp (E P - 1) := WithZero.exp_le_exp.2 (by omega)
  rw [show y₁ - a • y₀ - algebraMap k F (1 - a) * τ = (y₁ - τ * (1 + P.u)) - a • (y₀ - τ) + τ * P.u by
    simp only [Algebra.smul_def, map_sub, map_one]; ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ (j₁.trans le) ?_) ?_
  · rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (algebraMapLeOne P a)).trans (j₀.trans le)
  · rw [map_mul, hτ, P.withZeroIdentity.1, ← WithZero.exp_add]; exact le_of_eq (congrArg WithZero.exp (by omega))

theorem subEqWithZero_5 {a : k} (ha : a ≠ 1) : P.1 (y₁ - a • y₀) = WithZero.exp (E P) := by
  have e : P.1 (algebraMap k F (1 - a) * τ) = WithZero.exp (E P) := by
    rw [map_mul, P.2.2 _ (sub_ne_zero.2 ha.symm), one_mul, hτ]
  rw [← e]
  exact Valuation.map_eq_of_sub_lt _ ((algebraMapLeWithZero hτ j₀ j₁ a).trans_lt
    (by rw [e]; exact WithZero.exp_lt_exp.2 (by omega)))

omit [submoduleInProof_4 k F] in
theorem subIdentity_146 (a : k) : P.ev ((y₁ - a • y₀) / τ) = 1 - a := by
  have mvPowerSeriesConstantCoeff_5 : τ ≠ 0 := xNeZero hτ
  refine P.optionEquivLeftEqAeval ?_
  rw [show (y₁ - a • y₀) / τ - algebraMap k F (1 - a) = (y₁ - a • y₀ - algebraMap k F (1 - a) * τ) / τ by
    field_simp, map_div₀, hτ, div_lt_one₀ WithZero.exp_pos]
  exact (algebraMapLeWithZero hτ j₀ j₁ a).trans_lt (WithZero.exp_lt_exp.2 (by omega))

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem subEqWithZero_4 : P.1 (y₁ - y₀) = WithZero.exp (E P - 1) := by
  have e : P.1 (τ * P.u) = WithZero.exp (E P - 1) := by
    rw [map_mul, hτ, P.withZeroIdentity.1, ← WithZero.exp_add]; exact congrArg WithZero.exp (by omega)
  rw [← e]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [show y₁ - y₀ - τ * P.u = (y₁ - τ * (1 + P.u)) - (y₀ - τ) by ring, e]
  exact (Valuation.map_sub_le _ j₁ j₀).trans_lt (WithZero.exp_lt_exp.2 (by omega))

theorem valuationIdentityEqOne_8 {α β : k} (hα : α ≠ 1) (hαβ : α ≠ β) :
    P.valuationIdentity ((y₁ - β • y₀) / (y₁ - α • y₀) - algebraMap k F ((1 - β) / (1 - α))) = 1 := by
  have z0 : y₁ - α • y₀ ≠ 0 := xNeZero (subEqWithZero_5 hτ j₀ j₁ hα)
  have hc : (1 - β) / (1 - α) * (1 - α) = 1 - β := div_mul_cancel₀ _ (sub_ne_zero.2 hα.symm)
  have hc' : algebraMap k F ((1 - β) / (1 - α)) * (1 - algebraMap k F α) = 1 - algebraMap k F β := by
    rw [← map_one (algebraMap k F), ← map_sub, ← map_sub, ← map_mul, hc]
  have c1 : (1 : k) - (1 - β) / (1 - α) ≠ 0 := by
    intro h
    rw [sub_eq_zero, eq_div_iff (sub_ne_zero.2 hα.symm), one_mul] at h
    exact hαβ (sub_right_injective h)
  rw [show (y₁ - β • y₀) / (y₁ - α • y₀) - algebraMap k F ((1 - β) / (1 - α)) =
      algebraMap k F (1 - (1 - β) / (1 - α)) * (y₁ - y₀) / (y₁ - α • y₀) by
    rw [eq_div_iff z0, sub_mul, div_mul_cancel₀ _ z0]
    simp only [Algebra.smul_def, map_sub, map_one]
    linear_combination (-y₀) * hc']
  have v : P.1 (algebraMap k F (1 - (1 - β) / (1 - α)) * (y₁ - y₀) / (y₁ - α • y₀)) = WithZero.exp (-1) := by
    rw [map_div₀, map_mul, P.2.2 _ c1, one_mul, subEqWithZero_4 hτ j₀ j₁, subEqWithZero_5 hτ j₀ j₁ hα, ← WithZero.exp_sub]
    exact congrArg WithZero.exp (by omega)
  rw [orderEqZero v, neg_neg]

end matrixNeZero

end Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
