module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {R : Type*} [CommRing R] [IsDomain R] {π : R}

private theorem powDivisibility_44 (hπ : Prime π) {a₁ a₂ a₃ a₄ a₆ r s t : R} (h₁ : π ∣ a₁)
    (h₂ : π ^ 2 ∣ a₂) (h₃ : π ^ 2 ∣ a₃) (h₄ : π ^ 3 ∣ a₄) (h₆ : π ^ 4 ∣ a₆)
    (h₁' : π ∣ a₁ + 2 * s) (h₂' : π ^ 2 ∣ a₂ - s * a₁ + 3 * r - s ^ 2)
    (h₃' : π ^ 2 ∣ a₃ + r * a₁ + 2 * t)
    (hPowDvdAdd : π ^ 3 ∣ a₄ - s * a₃ + 2 * r * a₂ - (t + r * s) * a₁ + 3 * r ^ 2 - 2 * s * t)
    (hPowDivisibility_2 : π ^ 4 ∣ a₆ + r * a₄ + r ^ 2 * a₂ + r ^ 3 - t * a₃ - t ^ 2 - r * t * a₁) :
    π ∣ s ∧ π ^ 2 ∣ r ∧ π ^ 2 ∣ t := by
  have hπ₀ := hπ.ne_zero
  obtain ⟨α₁, rfl⟩ := h₁
  obtain ⟨α₂, rfl⟩ := h₂
  obtain ⟨α₃, rfl⟩ := h₃
  obtain ⟨hVariableChangeA_9, rfl⟩ := h₄
  obtain ⟨hVariableChangeA_10, rfl⟩ := h₆
  obtain ⟨β₁, e₁⟩ := h₁'
  obtain ⟨β₂, e₂⟩ := (dvd_pow_self π two_ne_zero).trans h₂'
  obtain ⟨β₃, e₃⟩ := (dvd_pow_self π two_ne_zero).trans h₃'
  obtain ⟨toLexInProof_12, e₄⟩ := (dvd_pow_self π three_ne_zero).trans hPowDvdAdd
  obtain ⟨hVariableChangeA_11, e₆⟩ := hPowDivisibility_2
  have hr : π ∣ r := hπ.dvd_of_dvd_pow (n := 3) ⟨4 * (π ^ 3 * hVariableChangeA_11 - π ^ 3 * hVariableChangeA_10 - r * π ^ 2 * hVariableChangeA_9 -
      r ^ 2 * π * α₂ + t * π * α₃ + r * t * α₁) + π * (β₃ - π * α₃ - r * α₁) ^ 2 -
      r * (toLexInProof_12 - π ^ 2 * hVariableChangeA_9 + s * π * α₃ - 2 * r * π * α₂ + (t + r * s) * α₁) -
      r * t * (β₁ - α₁), by
    linear_combination 4 * e₆ + (2 * t + π * (β₃ - π * α₃ - r * α₁)) * e₃ - r * e₄ -
      r * t * e₁⟩
  obtain ⟨ρ, rfl⟩ := hr
  have hs : π ∣ s := hπ.dvd_of_dvd_pow (n := 2)
    ⟨π * α₂ - s * α₁ + 3 * ρ - β₂, by linear_combination -e₂⟩
  have ht : π ∣ t := hπ.dvd_of_dvd_pow (n := 2)
    ⟨π ^ 2 * ρ ^ 3 - π ^ 3 * hVariableChangeA_11 + π ^ 3 * hVariableChangeA_10 + π ^ 3 * ρ * hVariableChangeA_9 + π ^ 3 * ρ ^ 2 * α₂ -
      π * t * α₃ - π * ρ * t * α₁, by linear_combination -e₆⟩
  obtain ⟨τ, rfl⟩ := ht
  have hτ : π ∣ τ := hπ.dvd_of_dvd_pow (n := 2) ⟨ρ ^ 3 - τ * α₃ - ρ * τ * α₁ +
      π * (hVariableChangeA_10 + ρ * hVariableChangeA_9 + ρ ^ 2 * α₂ - hVariableChangeA_11),
    mul_left_cancel₀ (pow_ne_zero 2 hπ₀) (by linear_combination -e₆)⟩
  obtain ⟨τ, rfl⟩ := hτ
  have hρ : π ∣ ρ := hπ.dvd_of_dvd_pow (n := 3) ⟨hVariableChangeA_11 - hVariableChangeA_10 - ρ * hVariableChangeA_9 - ρ ^ 2 * α₂ + τ * α₃ +
      τ ^ 2 + ρ * τ * α₁,
    mul_left_cancel₀ (pow_ne_zero 3 hπ₀) (by linear_combination e₆)⟩
  obtain ⟨ρ, rfl⟩ := hρ
  exact ⟨hs, ⟨ρ, by ring⟩, ⟨τ, by ring⟩⟩

private theorem powDvdT (hπ : Prime π) {a₁ a₂ a₃ a₄ a₆ r t : R}
    (h₁ : π ∣ a₁) (h₂ : π ^ 2 ∣ a₂) (h₃ : π ^ 3 ∣ a₃) (h₄ : π ^ 3 ∣ a₄) (h₆ : π ^ 5 ∣ a₆)
    (hr : π ^ 2 ∣ r) (ht : π ^ 2 ∣ t)
    (hPowDivisibility_2 : π ^ 5 ∣ a₆ + r * a₄ + r ^ 2 * a₂ + r ^ 3 - t * a₃ - t ^ 2 - r * t * a₁) :
    π ^ 3 ∣ t := by
  obtain ⟨α₁, rfl⟩ := h₁
  obtain ⟨α₂, rfl⟩ := h₂
  obtain ⟨α₃, rfl⟩ := h₃
  obtain ⟨hVariableChangeA_9, rfl⟩ := h₄
  obtain ⟨hVariableChangeA_10, rfl⟩ := h₆
  obtain ⟨ρ, rfl⟩ := hr
  obtain ⟨τ, rfl⟩ := ht
  obtain ⟨β, e⟩ := hPowDivisibility_2
  have hτ : π ∣ τ := hπ.dvd_of_dvd_pow (n := 2) ⟨hVariableChangeA_10 + ρ * hVariableChangeA_9 + π * ρ ^ 2 * α₂ + π * ρ ^ 3 -
      τ * α₃ - ρ * τ * α₁ - β,
    mul_left_cancel₀ (pow_ne_zero 4 hπ.ne_zero) (by linear_combination -e)⟩
  obtain ⟨τ, rfl⟩ := hτ
  exact ⟨τ, by ring⟩

private theorem HasCoefficientOrders.mono {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ hJumpEqJumpLift_2 : ℕ} (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆)
    (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃) (h₄ : j₄ ≤ i₄) (h₆ : hJumpEqJumpLift_2 ≤ i₆) :
    HasCoefficientOrders W j₁ j₂ j₃ j₄ hJumpEqJumpLift_2 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem powDivisibility_88 {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}
    {r s t : ℤ_[p]} (hW : HasCoefficientOrders W 1 2 2 3 4)
    (hW' : HasCoefficientOrders ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 2 2 3 4) :
    (p : ℤ_[p]) ∣ s ∧ (p : ℤ_[p]) ^ 2 ∣ r ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  simp only [HasCoefficientOrders, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul,
    pow_one] at hW hW'
  exact powDivisibility_44 PadicInt.prime_p hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2 hW'.1
    hW'.2.1 hW'.2.2.1 hW'.2.2.2.1 hW'.2.2.2.2

theorem primePadicInt : PrimeWeierstrassCurveCondition_21 := by
  rintro p _ W W' ⟨r, s, t, rfl⟩
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  refine ⟨fun hW hW' hb ↦ ?_, fun hW hW' ha ↦ ?_, fun hW hW' ha ↦ ?_⟩
  · obtain ⟨-, ⟨ρ, rfl⟩, -⟩ := powDivisibility_88 hW hW'
    obtain ⟨α₁, ha₁⟩ := hW.1
    obtain ⟨α₂, ha₂⟩ := hW.2.1
    obtain ⟨α₃, ha₃⟩ := hW.2.2.1
    obtain ⟨hVariableChangeA_9, hHahnSeriesIdentity_3⟩ := hW.2.2.2.1
    obtain ⟨β, hβ⟩ := hb
    simp only [variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul, b₂, b₄]
    refine ⟨β + 2 * ρ * (2 * hVariableChangeA_9 + α₁ * α₃) + p * ρ ^ 2 * (α₁ ^ 2 + 4 * α₂) + 4 * p * ρ ^ 3, ?_⟩
    rw [hβ, ha₁, ha₂, ha₃, hHahnSeriesIdentity_3]
    ring
  · obtain ⟨⟨σ, rfl⟩, ⟨ρ, rfl⟩, ht⟩ := powDivisibility_88
      (hW.mono le_rfl le_rfl (by norm_num) le_rfl (by norm_num))
      (hW'.mono le_rfl le_rfl (by norm_num) le_rfl (by norm_num))
    simp only [HasCoefficientOrders, variableChange_a₄, variableChange_a₆, inv_one, Units.val_one,
      one_pow, one_mul, pow_one] at hW hW' ⊢
    obtain ⟨τ, rfl⟩ := powDvdT hp hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2
      (dvd_mul_right _ _) ht hW'.2.2.2.2
    obtain ⟨α₁, ha₁⟩ := hW.1
    obtain ⟨α₂, ha₂⟩ := hW.2.1
    obtain ⟨α₃, ha₃⟩ := hW.2.2.1
    obtain ⟨γ, hγ⟩ := ha
    refine ⟨γ - σ * α₃ + 2 * ρ * α₂ - (τ + ρ * σ) * α₁ + 3 * ρ ^ 2 - 2 * σ * τ, ?_⟩
    rw [hγ, ha₁, ha₂, ha₃]
    ring
  · obtain ⟨-, ⟨ρ, rfl⟩, ht⟩ := powDivisibility_88
      (hW.mono le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num))
      (hW'.mono le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num))
    simp only [HasCoefficientOrders, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul,
      pow_one] at hW hW' ⊢
    obtain ⟨τ, rfl⟩ := powDvdT hp hW.1 hW.2.1 hW.2.2.1
      ((pow_dvd_pow _ (by norm_num)).trans hW.2.2.2.1) hW.2.2.2.2 (dvd_mul_right _ _) ht
      hW'.2.2.2.2
    obtain ⟨α₁, ha₁⟩ := hW.1
    obtain ⟨α₂, ha₂⟩ := hW.2.1
    obtain ⟨α₃, ha₃⟩ := hW.2.2.1
    obtain ⟨hVariableChangeA_9, hHahnSeriesIdentity_3⟩ := hW.2.2.2.1
    obtain ⟨γ, hγ⟩ := ha
    refine ⟨γ + ρ * hVariableChangeA_9 + ρ ^ 2 * α₂ + ρ ^ 3 - τ * α₃ - τ ^ 2 - ρ * τ * α₁, ?_⟩
    rw [hγ, ha₁, ha₂, ha₃, hHahnSeriesIdentity_3]
    ring

end Corollaries.ConductorCount
