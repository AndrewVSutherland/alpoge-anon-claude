module
public import P.EllipticGaloisImages.LatticeIsogenies.Multipliers

@[expose] public section

namespace Corollaries

private lemma subDistinct_5 {ω : ℂ} {t n : ℤ} (hPowEqMul_2 : ω ^ 2 = t * ω - n)
    (ht : t ^ 2 < 4 * n) : ω ≠ t - ω := by
  intro h
  have h0 : ((t ^ 2 - 4 * n : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (2 * ω - t) * h - 4 * hPowEqMul_2
  have : t ^ 2 - 4 * n = 0 := by exact_mod_cast h0
  omega

private lemma ringHomCongrFunEq_2 {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  simpa using τ.symm_apply_eq.mpr h.symm

private lemma ringHomCongrFunEq_4 {F : Type} [Field F] {σ : F →+* ℂ} {τ ρ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) (hρ : (ρ : ℂ →+* ℂ).comp σ = σ) :
    ((τ.trans ρ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h1 : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  have h2 : ρ (σ x) = σ x := by simpa using RingHom.congr_fun hρ x
  simp [h1, h2]

theorem xIdentity_105 {F : Type} [Field F] (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} {ω : ℂ}
    {t n : ℤ} (hPowEqMul_2 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (hMulMemMultipliers : ∀ β ∈ multipliersInProof L₁ L₂, β * ω ∈ multipliersInProof L₁ L₂) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multipliersInProof L₁ L₂) (hValueNeZero_43 : β₀ ≠ 0)
    (hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ multipliersInProof L₁ L₂, τ β ∈ multipliersInProof L₁ L₂)
    (hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω)
    (htrivImpl : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → ∀ β ∈ multipliersInProof L₁ L₂, τ β = β) :
    ∃ x ∈ multipliersInProof L₁ L₂, x ≠ 0 ∧ ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ x = x := by
  by_cases hallImpl : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω
  · exact ⟨β₀, hβ₀, hValueNeZero_43, fun τ hτ => htrivImpl τ hτ (hallImpl τ hτ) β₀ hβ₀⟩
  simp only [not_forall] at hallImpl
  obtain ⟨τ₁, hτ₁, hTransApply_5⟩ := hallImpl
  have hNeInProof := subDistinct_5 hPowEqMul_2 ht
  have hResolveLeftIdentity_3 : τ₁ ω = t - ω := (hω τ₁ hτ₁).resolve_left hTransApply_5
  have homogeneousComponentMemMove : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = t - ω →
      ∀ β ∈ multipliersInProof L₁ L₂, τ β = τ₁ β := by
    intro τ hτ hEqInProof_55 β hβ
    have hfix : (τ.trans τ₁.symm) ω = ω := by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hEqInProof_55, hResolveLeftIdentity_3]
    have := htrivImpl _ (ringHomCongrFunEq_4 hτ (ringHomCongrFunEq_2 hτ₁)) hfix β hβ
    rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] at this
  have hinv : ∀ β ∈ multipliersInProof L₁ L₂, τ₁ (τ₁ β) = β := by
    intro β hβ
    have hfix : (τ₁.trans τ₁) ω = ω := by
      rw [RingEquiv.trans_apply, hResolveLeftIdentity_3, map_sub, map_intCast, hResolveLeftIdentity_3]
      ring
    simpa using htrivImpl _ (ringHomCongrFunEq_4 hτ₁ hτ₁) hfix β hβ
  have hsum : ∀ β ∈ multipliersInProof L₁ L₂, β + τ₁ β ∈ multipliersInProof L₁ L₂ ∧
      ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ (β + τ₁ β) = β + τ₁ β := by
    intro β hβ
    have hβ' := hH τ₁ hτ₁ β hβ
    refine ⟨add_mem hβ hβ', fun τ hτ => ?_⟩
    rcases hω τ hτ with hEqInProof_55 | hEqInProof_55
    · rw [map_add, htrivImpl τ hτ hEqInProof_55 β hβ, htrivImpl τ hτ hEqInProof_55 _ hβ']
    · rw [map_add, homogeneousComponentMemMove τ hτ hEqInProof_55 β hβ, homogeneousComponentMemMove τ hτ hEqInProof_55 _ hβ', hinv β hβ, add_comm]
  by_cases h0 : β₀ + τ₁ β₀ = 0
  · have hPowIdentity_263 := hMulMemMultipliers β₀ hβ₀
    obtain ⟨hmem, hfix⟩ := hsum _ hPowIdentity_263
    refine ⟨_, hmem, ?_, hfix⟩
    have hAlgebraMapIdentity_9 : τ₁ β₀ = -β₀ := by linear_combination h0
    rw [map_mul, hAlgebraMapIdentity_9, hResolveLeftIdentity_3]
    have h2 : (2 : ℂ) * ω - t ≠ 0 := fun h => hNeInProof (by linear_combination h)
    have : β₀ * ω + -β₀ * (t - ω) = β₀ * (2 * ω - t) := by ring
    rw [this]
    exact mul_ne_zero hValueNeZero_43 h2
  · obtain ⟨hmem, hfix⟩ := hsum _ hβ₀
    exact ⟨_, hmem, h0, hfix⟩

end Corollaries
