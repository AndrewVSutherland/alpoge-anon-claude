module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}

private lemma IsModelOf.isModelOf (hW : IsModelOf W E) (h : VariableChangeCondition W W') :
    IsModelOf W' E := by
  obtain ⟨C, hC⟩ := hW
  obtain ⟨r, s, t, rfl⟩ := h
  refine ⟨VariableChange.baseChange ⟨1, r, s, t⟩ ℚ_[p] * C, ?_⟩
  rw [mul_smul, hC]
  exact map_variableChange _ _ _

private lemma VariableChangeCondition.variableChangeEq (h : VariableChangeCondition W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma IsModelOf.valueNeZero_454 (hW : IsModelOf W E) (hE : E.Δ ≠ 0) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact hE (by simpa using h)

private lemma IsModelOf.wittVectorIdentity_14 (hW : IsModelOf W E) (h : HasCoefficientOrders W 1 2 3 4 6) :
    ∃ W₁ : WeierstrassCurve ℤ_[p], IsModelOf W₁ E ∧ W.Δ = (p : ℤ_[p]) ^ 12 * W₁.Δ := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩ * C, ?_⟩, ?_⟩
  · rw [mul_smul, hC]
    ext <;> simp [variableChange_def, baseChange, h₁, h₂, h₃, h₄, h₆] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃, h₄, h₆]
    ring

private lemma weierstrassCurveValuation (weierstrassCurve_31 : PrimeWeierstrassCurveCondition_8) (hE : E.Δ ≠ 0) (n : ℕ) :
    ∀ W : WeierstrassCurve ℤ_[p], W.Δ.valuation = n → IsModelOf W E →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W' E ∧ IsTateFormImpl W' κ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  obtain ⟨W', hT, ⟨κ, hκ⟩ | hordImpl⟩ := weierstrassCurve_31 p W (hW.valueNeZero_454 hE)
  · exact ⟨W', κ, hW.isModelOf hT, hκ⟩
  obtain ⟨W₁, hW₁, hΔ⟩ := (hW.isModelOf hT).wittVectorIdentity_14 hordImpl
  have hΔ₁ : W₁.Δ ≠ 0 := hW₁.valueNeZero_454 hE
  refine ih _ ?_ W₁ rfl hW₁
  rw [← hn, ← hT.variableChangeEq, hΔ, PadicInt.valuation_p_pow_mul _ _ hΔ₁]
  omega

theorem existsIsIntegralIntegralModel : CorollariesConductorCountCondition_15 := by
  intro weierstrassCurve_31 p _ E hE
  obtain ⟨C, hC⟩ := exists_isIntegral ℤ_[p] E
  exact weierstrassCurveValuation weierstrassCurve_31 hE _ (integralModel ℤ_[p] (C • E)) rfl
    ⟨C, (baseChange_integralModel_eq ℤ_[p] (C • E)).symm⟩

end Corollaries.ConductorCount
