import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValueEqZero
import P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomialNeAeval
import P.EffectiveAbelianVarieties.RationalPeriodLattices.Lattice

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

theorem topInt : SubmoduleEvenCondition := by
  intro g k Γ X U ν top measureInProof_22 hU
  obtain ⟨e, he, hW⟩ := existsApplySymmApplyRefl X.pNeEval _ hU
  obtain ⟨⟨δ, δ₀, hδ⟩, u, hu, maxInProof_112⟩ := SubmoduleEvenCondition.valueEqZero_117 he top hW
  obtain ⟨F₁, F₂, h₁, h₂, z₁, n₁, n₂⟩ := SubmoduleEvenCondition.mvPolynomialNeAeval_3 X.pNeEval (y := existsEncArr u) fun l hl =>
    hu (submoduleIff_14.2 ⟨l, injectiveInProof_33 (by rw [hl, zmultiplesCarrierIdentity])⟩)
  have int : ∀ m, ∃ m₁ m₂, (δ : ℝ) • (weierstrassPIdentity m - e (weierstrassPIdentity m)) = weierstrassPIdentity m₁ ∧ (δ : ℝ) • e (weierstrassPIdentity m) = weierstrassPIdentity m₂ := fun m => by
    obtain ⟨m', hm'⟩ := hδ m
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hm'
    refine ⟨(δ : ℤ) • m + (-1 : ℤ) • m', m', ?_, hm'⟩
    rw [SpanBoundArithmeticActionCondition.addIdentity_8, SpanBoundArithmeticActionCondition.symEq, SpanBoundArithmeticActionCondition.symEq, ← hm', smul_sub]
    push_cast
    module
  have c₀ : ν * δ ≠ 0 := mul_ne_zero measureInProof_22 δ₀
  have parts : ∀ l ∈ X.lattice, (∃ m, ((ν * δ : ℕ) : ℝ) • (existsEncArr l - e (existsEncArr l)) = weierstrassPIdentity m) ∧
      ∃ m, ((ν * δ : ℕ) : ℝ) • e (existsEncArr l) = weierstrassPIdentity m := by
    intro l hl
    obtain ⟨m, rfl⟩ := submoduleIff_14.1 (X.le hl)
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := int m
    rw [zmultiplesCarrierIdentity]
    refine ⟨⟨(ν : ℤ) • m₁, ?_⟩, (ν : ℤ) • m₂, ?_⟩
    · rw [SpanBoundArithmeticActionCondition.symEq, ← hm₁, Nat.cast_mul, mul_smul, Int.cast_natCast]
    · rw [SpanBoundArithmeticActionCondition.symEq, ← hm₂, Nat.cast_mul, mul_smul, Int.cast_natCast]
  refine ⟨2 * (ν * δ), mul_ne_zero two_ne_zero c₀, even_two_mul _,
    fun x => F₁ (((ν * δ : ℕ) : ℝ) • (x - e x)) * F₂ (((ν * δ : ℕ) : ℝ) • e x), fun h0 => ?_,
    SubmoduleEvenCondition.latticeInProof_7 X.pNeEval he _ h₁ h₂ parts, fun x v hvImpl hx => ?_⟩
  · have matrixInProof_11 : ((ν * δ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c₀
    have := congrFun h0 (((ν * δ : ℕ) : ℝ)⁻¹ • existsEncArr u)
    simp only [map_smul, maxInProof_112, smul_zero, sub_zero, smul_inv_smul₀ matrixInProof_11, Pi.zero_apply] at this
    exact mul_ne_zero n₁ n₂ this
  · obtain ⟨l, hl, hl'⟩ := ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData.latticeIff.1 hx
    obtain ⟨m₀, rfl⟩ := submoduleIff_14.1 (X.le hl)
    obtain ⟨m₁, -, hm₁, -⟩ := int m₀
    have ev : e v = v := (hW v).2 hvImpl
    have key : ((ν * δ : ℕ) : ℝ) • (x - e x) = weierstrassPIdentity m₁ := by
      rw [← hm₁, ← zmultiplesCarrierIdentity, hl', map_sub, map_nsmul, ev, ← Nat.cast_smul_eq_nsmul ℝ ν x,
        ← Nat.cast_smul_eq_nsmul ℝ ν (e x), Nat.cast_mul]
      module
    have z := congrFun (h₁.2 _ (submoduleMembership_12 m₁)) 0
    simp only [algebraicIndependentEqZero, zmultiplesCarrierIdentity, zero_add, z₁] at z
    show F₁ _ * F₂ _ = 0
    rw [key, (mul_eq_zero.1 z).resolve_left (SpanBoundArithmeticActionCondition.valueNeZero _), zero_mul]

end ExplicitAbelianVarieties.ThetaHeights
