module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padicIntIff (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem addEqPow_33 (a₁ a₂ : ZMod p) (h : a₁ ^ 2 + 4 * a₂ = 0) :
    ∃ s : ZMod p, a₁ + 2 * s = 0 ∧ a₂ - s * a₁ - s ^ 2 = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨a₂, ?_⟩
    decide +revert
  · have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    refine ⟨-a₁ / 2, by field_simp; ring, ?_⟩
    field_simp
    linear_combination h

private theorem locIdentity_5 (W : WeierstrassCurve ℤ_[p]) (hb : (p : ℤ_[p]) ∣ W.b₂) :
    ∃ s : ℤ_[p], (p : ℤ_[p]) ∣ W.a₁ + 2 * s ∧ (p : ℤ_[p]) ∣ W.a₂ - s * W.a₁ - s ^ 2 := by
  rw [padicIntIff] at hb
  obtain ⟨σ, h₁, h₂⟩ := addEqPow_33 (PadicInt.toZMod W.a₁) (PadicInt.toZMod W.a₂)
    (by simpa [b₂, map_ofNat] using hb)
  refine ⟨(σ.val : ℤ_[p]), ?_, ?_⟩ <;> simpa [padicIntIff, map_ofNat]

private noncomputable def mvPolynomialDvdAeval (s : ℤ_[p]) : VariableChange ℤ_[p] := ⟨1, 0, s, 0⟩

section ValuationFilterCondition

variable (W : WeierstrassCurve ℤ_[p]) (s : ℤ_[p])

private theorem addIdentity_1068 : (mvPolynomialDvdAeval s • W).a₁ = W.a₁ + 2 * s := by
  simp [mvPolynomialDvdAeval, variableChange_def]

private theorem powIdentity_774 : (mvPolynomialDvdAeval s • W).a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by
  simp [mvPolynomialDvdAeval, variableChange_def]

private theorem variableChangeDefEq : (mvPolynomialDvdAeval s • W).a₃ = W.a₃ := by
  simp [mvPolynomialDvdAeval, variableChange_def]

private theorem mulIdentity_1257 : (mvPolynomialDvdAeval s • W).a₄ = W.a₄ - s * W.a₃ := by
  simp [mvPolynomialDvdAeval, variableChange_def]

private theorem variableChangeDefEq_2 : (mvPolynomialDvdAeval s • W).a₆ = W.a₆ := by
  simp [mvPolynomialDvdAeval, variableChange_def]

private theorem variableChangeBEq : (mvPolynomialDvdAeval s • W).b₂ = W.b₂ := by
  simp [mvPolynomialDvdAeval, variableChange_b₂]

private theorem variableChangeBEq_3 : (mvPolynomialDvdAeval s • W).b₆ = W.b₆ := by
  simp [mvPolynomialDvdAeval, variableChange_b₆]

private theorem variableChangeBEq_2 : (mvPolynomialDvdAeval s • W).b₈ = W.b₈ := by
  simp [mvPolynomialDvdAeval, variableChange_b₈]

private theorem hasCuspAtOrigin (h : HasCuspAtOrigin W) : HasCuspAtOrigin (mvPolynomialDvdAeval s • W) := by
  obtain ⟨h₃, h₄, h₆, hb⟩ := h
  rw [HasCuspAtOrigin, variableChangeDefEq, mulIdentity_1257, variableChangeDefEq_2, variableChangeBEq]
  exact ⟨h₃, dvd_sub h₄ (dvd_mul_of_dvd_right h₃ s), h₆, hb⟩

end ValuationFilterCondition

private theorem hasCoefficientOrders_2 {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ : ℕ}
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (h₁ : 1 ≤ i₁) (h₂ : 1 ≤ i₂) (h₃ : 1 ≤ i₃)
    (h₄ : 1 ≤ i₄) (h₆ : 1 ≤ i₆) : HasCoefficientOrders W 1 1 1 1 1 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem existsHasCoefficientOrders (W : WeierstrassCurve ℤ_[p])
    (h : HasCuspAtOrigin W) : ∃ s : ℤ_[p], HasCoefficientOrders (mvPolynomialDvdAeval s • W) 1 1 1 1 1 := by
  obtain ⟨s, h₁, h₂⟩ := locIdentity_5 W h.2.2.2
  obtain ⟨h₃, h₄, h₆, -⟩ := hasCuspAtOrigin W s h
  refine ⟨s, ?_⟩
  simp only [HasCoefficientOrders, pow_one, addIdentity_1068, powIdentity_774]
  exact ⟨h₁, h₂, h₃, h₄, h₆⟩

theorem typeIAbsurd_2 : PrimeWeierstrassCurveCondition_17 := by
  intro p _ W κ hW hκ
  cases κ with
  | typeI n => exact absurd rfl (hκ n)
  | typeII | typeIII | typeIV =>
    obtain ⟨s, hs⟩ := existsHasCoefficientOrders W hW.1
    refine ⟨mvPolynomialDvdAeval s, hs, ?_⟩
    simp only [IsTateFormImpl, variableChangeDefEq_2, variableChangeBEq_3, variableChangeBEq_2] at hW ⊢
    exact ⟨hasCuspAtOrigin W s hW.1, hW.2⟩
  | typeIStar n =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    cases n with
    | zero => exact hasCoefficientOrders_2 hW.1 le_rfl le_rfl (by omega) (by omega) (by omega)
    | succ n =>
      exact hasCoefficientOrders_2 hW.1.1 le_rfl le_rfl (by omega) (by omega) (by omega)
  | typeIVStar | typeIIIStar | typeIIStar =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    exact hasCoefficientOrders_2 hW.1 le_rfl (by omega) (by omega) (by omega) (by omega)

end Corollaries
