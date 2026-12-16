import P.EffectiveAbelianVarieties.TraceHeightBounds.DenseEven
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm
import P.EffectiveAbelianVarieties.ThetaValueHeights.ActionCover

namespace ExplicitAbelianVarieties.ThetaHeights.DepMatrixCondition

open ThetaCharacteristics.K Matrix

open private isCompactIdentity from P.EffectiveAbelianVarieties.TraceHeightBounds.DenseEven
open private differentiableInProof_5 from P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem memAddSubgroupInProof (X : SubgroupRingAutMatrixActionData g k Γ) {q : ℕ} {F : V (Fin g) → ℂ}
    (h : ActionCondition X.Ω X.lattice q F) : ExplicitAbelianVarieties.WittVectorMvPolynomialCondition k X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  have mem : ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) ∈ ChartsAndUniformization.submoduleInProof_19 (Fin g) := by
    simp only [ChartsAndUniformization.submoduleInProof_19, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun i => ⟨l.1 i, by simp⟩, fun i => ⟨l.2 i, by simp⟩⟩
  convert h.2 _ (X.exponent _ mem) using 2
  ext i <;> simp [ChartsAndUniformization.existsEncArr, weierstrassPIdentity]

private theorem powGtInlIdentity {Ω : Matrix (Fin g) (Fin g) ℂ} {N M : ℕ} (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hN : Even N)
    (b : toLexInProof (Fin g) N) : ExplicitAbelianVarieties.WittVectorMvPolynomialCondition M Ω (N ^ 2) fun a => inlIdentity N Ω a b := by
  refine ⟨⟨fun z => periodPair N Ω z b, differentiable_pi.1 (differentiableInProof_5 mvPowerSeriesPderiv N) b, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · beta_reduce
    rw [congrFun (mvPowerSeriesPderiv.inlIdentityEqPow N a) b, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · have e1 : (M : ℝ) • weierstrassPIdentity l = weierstrassPIdentity ((M : ℤ) • l) := by
      ext i <;> simp [weierstrassPIdentity]
    rw [algebraicIndependentEqZero, e1, congrFun (mvPowerSeriesPderiv.inlIdentityEqSym hN a _) b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← SpanBoundArithmeticActionCondition.addEqMul,
      symIdentity_17]
    push_cast
    rw [show ((N : ℂ) ^ 2 * -(sym a (weierstrassPIdentity ((M : ℤ) • l)) : ℂ) + (N : ℂ) ^ 2 * (sym a (weierstrassPIdentity ((M : ℤ) • l)) : ℂ)) = 0 by
      ring, SpanBoundArithmeticActionCondition.oneIdentity, one_mul]

theorem coneNeInl {Ω : Matrix (Fin g) (Fin g) ℂ} {ι : Type} [Fintype ι] {N M : ℕ} (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hN : Even N)
    (N₀ : N ≠ 0) (M₀ : M ≠ 0) {P : ι → V (Fin g) → ℂ} (hP : ∀ l, ExplicitAbelianVarieties.WittVectorMvPolynomialCondition M Ω (N ^ 2) (P l)) :
    ∃ φ : (Fin g → ℂ) → ι ⊕ toLexInProof (Fin g) N → ℂ, Cone Set.univ φ ∧
      ∀ a, ∃ e : ℂ, e ≠ 0 ∧ ∀ l, P l a = e * φ (mapsToIdentity Ω a) (.inl l) := by
  obtain ⟨R, hR⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  have E := addSubgroupInProof_9 mvPowerSeriesPderiv hN N₀
  choose f hf e using fun l => (hP l).differentiableAtGtTop
  let φ : (Fin g → ℂ) → ι ⊕ toLexInProof (Fin g) N → ℂ := fun z => Sum.elim (f · z) (periodPair N Ω z)
  have fac (l a) : P l a = ex ((N : ℂ) ^ 2 * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) * φ (mapsToIdentity Ω a) (.inl l) := by
    rw [e]
    push_cast
    rfl
  let ψ : ι ⊕ toLexInProof (Fin g) N → V (Fin g) → ℂ := fun j a => Sum.elim (P · a) (inlIdentity N Ω a) j
  have value (a) : (ψ · a) = ex ((N : ℂ) ^ 2 * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) • φ (R a) := funext fun j => by
    rw [hR]
    cases j with
    | inl l => exact fac l a
    | inr b => exact congrFun (mvPowerSeriesPderiv.inlIdentityEqPow N a) b
  have polynomialDerivative_8 : Differentiable ℂ φ := differentiable_pi.2 fun j => by
    cases j with
    | inl l => exact hf l
    | inr b => exact differentiable_pi.1 E.differentiable b
  let W : (ι ⊕ toLexInProof (Fin g) N → ℂ) →L[ℂ] (toLexInProof (Fin g) N → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : periodPair N Ω = W ∘ φ := rfl
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, φ z = c • φ w := by
    have hψ (j) : ExplicitAbelianVarieties.WittVectorMvPolynomialCondition M Ω (N ^ 2) (ψ j) := by
      cases j with
      | inl l => exact hP l
      | inr b => exact powGtInlIdentity mvPowerSeriesPderiv hN b
    obtain ⟨C, hC, cover⟩ := isCompactIdentity mvPowerSeriesPderiv E M₀ hψ
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (SpanBoundArithmeticActionCondition.valueNeZero _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  refine ⟨φ, ⟨isOpen_univ, isPreconnected_univ, analyticOnNhdInProof isOpen_univ polynomialDerivative_8.differentiableOn,
    fun z _ o => E.ne_zero z (by rw [comp, Function.comp_apply, o, map_zero]), compact,
    fun z _ t c ht => E.matrixIsSymm z t c (by
      rw [comp, (W.hasFDerivAt.comp z (polynomialDerivative_8 z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩, fun a => ⟨_, SpanBoundArithmeticActionCondition.valueNeZero _, fun l => fac l a⟩⟩

end ExplicitAbelianVarieties.ThetaHeights.DepMatrixCondition
