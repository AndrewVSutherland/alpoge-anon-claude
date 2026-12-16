module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma variableChangeOneDef (W : WeierstrassCurve ℤ_[p]) : VariableChangeCondition W W :=
  ⟨0, 0, 0, by rw [← VariableChange.one_def, one_smul]⟩

private lemma wInProof_2 {W W' W'' : WeierstrassCurve ℤ_[p]} (h : VariableChangeCondition W W')
    (h' : VariableChangeCondition W' W'') : VariableChangeCondition W W'' := by
  obtain ⟨r, s, t, rfl⟩ := h
  obtain ⟨r', s', t', rfl⟩ := h'
  refine ⟨r' + r, s' + s, t' + r' * s + t, ?_⟩
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def]

private lemma variableChangeEq_2 {W W' : WeierstrassCurve ℤ_[p]}
    (h : VariableChangeCondition W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma powIffValuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma valuationDistinct_22 (hstepImpl : PrimeWeierstrassCurveCondition_34) (hbdImpl : PrimeWeierstrassCurveCondition_4) (d : ℕ) :
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ_[p]), 1 ≤ n → HasStarOrders W n → W.Δ ≠ 0 →
      W.Δ.valuation < n + d →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (k : ℕ), VariableChangeCondition W W' ∧
        IsTateFormImpl W' (.typeIStar (k + 1)) := by
  induction d with
  | zero =>
    intro n W hn hW hΔ hvImpl
    have := (powIffValuation hΔ _).1 (hbdImpl p W n hn hW).1
    omega
  | succ d ih =>
    intro n W hn hW hΔ hvImpl
    by_cases ht : SatisfiesStarCondition W n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨W, k, variableChangeOneDef W, hW, ht⟩
    · obtain ⟨W', hW', hHWHstep⟩ := hstepImpl p W n hn hW ht
      have hValueNeZero_15 := variableChangeEq_2 hW'
      obtain ⟨W'', k, hScInProof_3, hk⟩ :=
        ih (n + 1) W' (by omega) hHWHstep (by rwa [hValueNeZero_15]) (by rw [hValueNeZero_15]; omega)
      exact ⟨W'', k, wInProof_2 hW' hScInProof_3, hk⟩

theorem hcuspHstep : CorollariesConductorCountCondition_6 := by
  intro hcusp hTwoCubicEqAdd oneLeExpExp hstepImpl hbdImpl p _ W hΔ
  have hform : ∀ W' : WeierstrassCurve ℤ_[p], VariableChangeCondition W W' → ∀ κ, IsTateFormImpl W' κ →
      ∃ W'' : WeierstrassCurve ℤ_[p], VariableChangeCondition W W'' ∧
        ((∃ κ, IsTateFormImpl W'' κ) ∨ HasCoefficientOrders W'' 1 2 3 4 6) :=
    fun W' h κ hκ => ⟨W', h, Or.inl ⟨κ, hκ⟩⟩
  by_cases hmult : (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄
  swap
  · refine hform W (variableChangeOneDef W) (.typeI W.Δ.valuation)
      ⟨(powIffValuation hΔ _).2 le_rfl, by rw [powIffValuation hΔ]; omega, ?_⟩
    by_contra! h
    exact hmult ⟨by simpa using (powIffValuation hΔ 1).2 (by omega), h.2⟩
  obtain ⟨W₁, h₁, hc⟩ := hcusp p W hmult.1 hmult.2
  by_cases h₆ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆
  swap
  · exact hform W₁ h₁ .typeII ⟨hc, h₆⟩
  by_cases h₈ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈
  swap
  · exact hform W₁ h₁ .typeIII ⟨hc, h₆, h₈⟩
  by_cases hNormLtOne_2 : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆
  swap
  · exact hform W₁ h₁ .typeIV ⟨hc, h₆, h₈, hNormLtOne_2⟩
  obtain ⟨W₂, h₂, ho₂⟩ := hTwoCubicEqAdd p W₁ hc h₆ h₈ hNormLtOne_2
  replace h₂ := wInProof_2 h₁ h₂
  by_cases hd : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W₂
  swap
  · exact hform W₂ h₂ (.typeIStar 0) ⟨ho₂, hd⟩
  obtain ⟨W₃, h₃, hWInProof_7⟩ := (oneLeExpExp p W₂).1 ho₂ hd
  replace h₃ := wInProof_2 h₂ h₃
  have hMulIdentity_178 : W₃.Δ = W.Δ := variableChangeEq_2 h₃
  by_cases ha₂ : (p : ℤ_[p]) ^ 2 ∣ W₃.a₂
  swap
  · obtain ⟨flatSndOfIsPullbackScheme, k, h₄, hk⟩ := valuationDistinct_22 hstepImpl hbdImpl W.Δ.valuation 1 W₃ le_rfl
      ⟨hWInProof_7, ha₂⟩ (by rwa [hMulIdentity_178]) (by rw [hMulIdentity_178]; omega)
    exact hform flatSndOfIsPullbackScheme (wInProof_2 h₃ h₄) _ hk
  have hHasCoefficientOrdersIdentity : HasCoefficientOrders W₃ 1 2 2 3 4 := ⟨hWInProof_7.1, ha₂, hWInProof_7.2.2⟩
  by_cases hb : (p : ℤ_[p]) ^ 5 ∣ W₃.b₆
  swap
  · exact hform W₃ h₃ .typeIVStar ⟨hHasCoefficientOrdersIdentity, hb⟩
  obtain ⟨flatSndOfIsPullbackScheme, h₄, hWInProof_9⟩ := (oneLeExpExp p W₃).2 hHasCoefficientOrdersIdentity hb
  replace h₄ := wInProof_2 h₃ h₄
  by_cases hHahnSeriesIdentity_3 : (p : ℤ_[p]) ^ 4 ∣ flatSndOfIsPullbackScheme.a₄
  swap
  · exact hform flatSndOfIsPullbackScheme h₄ .typeIIIStar ⟨hWInProof_9, hHahnSeriesIdentity_3⟩
  have hHasCoefficientOrdersIdentity_2 : HasCoefficientOrders flatSndOfIsPullbackScheme 1 2 3 4 5 :=
    ⟨hWInProof_9.1, hWInProof_9.2.1, hWInProof_9.2.2.1, hHahnSeriesIdentity_3, hWInProof_9.2.2.2.2⟩
  by_cases hHahnSeriesIdentity_4 : (p : ℤ_[p]) ^ 6 ∣ flatSndOfIsPullbackScheme.a₆
  swap
  · exact hform flatSndOfIsPullbackScheme h₄ .typeIIStar ⟨hHasCoefficientOrdersIdentity_2, hHahnSeriesIdentity_4⟩
  exact ⟨flatSndOfIsPullbackScheme, h₄, Or.inr ⟨hWInProof_9.1, hWInProof_9.2.1, hWInProof_9.2.2.1, hHahnSeriesIdentity_3, hHahnSeriesIdentity_4⟩⟩

end Corollaries.ConductorCount
