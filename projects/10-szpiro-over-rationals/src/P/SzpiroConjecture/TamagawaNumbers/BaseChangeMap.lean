module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma subMemIdeal_5 (x : ℤ_[p]) :
    ∃ n : ℤ, x - n ∈ Ideal.span {(p : ℤ_[p]) ^ 6} :=
  ⟨PadicInt.appr x 6, by simpa using PadicInt.appr_spec 6 x⟩

private lemma powDvdY_7 {x : ℤ_[p]} {y : ℤ} {i : ℕ} (hi : i ≤ 6)
    (h : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6}) x = Ideal.Quotient.mk _ (y : ℤ_[p]))
    (hx : (p : ℤ_[p]) ^ i ∣ x) : (p : ℤ) ^ i ∣ y := by
  rw [← PadicInt.pow_p_dvd_int_iff]
  have hxy := (pow_dvd_pow _ hi).trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  simpa using dvd_sub hx hxy

private lemma powIdentity_1159 {W : WeierstrassCurve ℤ}
    {r s t : ℤ_[p]} (h : HasCoefficientOrders
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]) 1 2 3 4 6) :
    ∃ C : VariableChange ℤ, C.u = 1 ∧ (p : ℤ) ∣ (C • W).a₁ ∧ (p : ℤ) ^ 2 ∣ (C • W).a₂ ∧
      (p : ℤ) ^ 3 ∣ (C • W).a₃ ∧ (p : ℤ) ^ 4 ∣ (C • W).a₄ ∧ (p : ℤ) ^ 6 ∣ (C • W).a₆ := by
  obtain ⟨r₀, hr⟩ := subMemIdeal_5 r
  obtain ⟨s₀, hs⟩ := subMemIdeal_5 s
  obtain ⟨t₀, ht⟩ := subMemIdeal_5 t
  have hmapImpl :
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) =
      (((⟨1, r₀, s₀, t₀⟩ : VariableChange ℤ) • W).baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) := by
    simp only [baseChange, ← map_variableChange]
    congr 1
    ext
    · simp
    · exact Ideal.Quotient.eq.mpr (by simpa using hr)
    · exact Ideal.Quotient.eq.mpr (by simpa using hs)
    · exact Ideal.Quotient.eq.mpr (by simpa using ht)
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact ⟨⟨1, r₀, s₀, t₀⟩, rfl,
    by simpa using powDvdY_7 (by norm_num) (congrArg a₁ hmapImpl) h₁,
    powDvdY_7 (by norm_num) (congrArg a₂ hmapImpl) h₂,
    powDvdY_7 (by norm_num) (congrArg a₃ hmapImpl) h₃,
    powDvdY_7 (by norm_num) (congrArg a₄ hmapImpl) h₄,
    powDvdY_7 le_rfl (congrArg a₆ hmapImpl) h₆⟩

private lemma baseChangeIdentity_7 {W : WeierstrassCurve ℤ} (h₁ : (p : ℤ) ∣ W.a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ W.a₂) (h₃ : (p : ℤ) ^ 3 ∣ W.a₃) (h₄ : (p : ℤ) ^ 4 ∣ W.a₄)
    (h₆ : (p : ℤ) ^ 6 ∣ W.a₆) :
    ∃ (W₁ : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W₁.baseChange ℚ = C • W.baseChange ℚ ∧ W.Δ = (p : ℤ) ^ 12 * W₁.Δ := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₃, hc₃⟩ := h₃
  obtain ⟨c₄, hc₄⟩ := h₄
  obtain ⟨c₆, hValueNeZero_19⟩ := h₆
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨Units.mk0 (p : ℚ) hp, 0, 0, 0⟩, ?_, ?_⟩
  · ext <;> simp [variableChange_def, baseChange, hc₁, hc₂, hc₃, hc₄, hValueNeZero_19] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, hc₁, hc₂, hc₃, hc₄, hValueNeZero_19]
    ring

private lemma notIsGloballyMinimal {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℤ) (hu : C.u = 1) (h₁ : (p : ℤ) ∣ (C • W).a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ (C • W).a₂) (h₃ : (p : ℤ) ^ 3 ∣ (C • W).a₃)
    (h₄ : (p : ℤ) ^ 4 ∣ (C • W).a₄) (h₆ : (p : ℤ) ^ 6 ∣ (C • W).a₆) : ¬ IsGloballyMinimal W := by
  obtain ⟨W₁, C₁, hW₁, hΔ₁⟩ := baseChangeIdentity_7 h₁ h₂ h₃ h₄ h₆
  have hValueNonneg_114 : (C • W).Δ = W.Δ := by simp [variableChange_Δ, hu]
  rw [hValueNonneg_114] at hΔ₁
  intro hminImpl
  have hle := hminImpl (C₁ * C.baseChange ℚ) W₁ (by
    rw [hW₁, mul_smul, VariableChange.baseChange, baseChange, baseChange, map_variableChange])
  have hNeInProof : W₁.Δ ≠ 0 := by
    rintro h0
    exact hΔ (by rw [hΔ₁, h0, mul_zero])
  have hp1 : (1 : ℤ) < |(p : ℤ) ^ 12| := by
    rw [abs_of_nonneg (by positivity)]
    exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
  rw [hΔ₁, abs_mul] at hle
  exact absurd hle (not_le.2 (lt_mul_of_one_lt_left (abs_pos.2 hNeInProof) hp1))

theorem baseChangeMap_4 : CorollariesCondition_417 := by
  intro weierstrassCurve_31 W p _ hΔ hminImpl
  have hMvPolynomialIdentity_20 : (W.baseChange ℤ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  obtain ⟨W', ⟨r, s, t, rfl⟩, ⟨κ, hκ⟩ | hordImpl⟩ := weierstrassCurve_31 p _ hMvPolynomialIdentity_20
  · exact ⟨⟨1, r, s, t⟩, κ, rfl, hκ⟩
  · obtain ⟨C, hu, h₁, h₂, h₃, h₄, h₆⟩ := powIdentity_1159 hordImpl
    exact absurd hminImpl (notIsGloballyMinimal hΔ C hu h₁ h₂ h₃ h₄ h₆)

end Corollaries
