module
public import P.EllipticGaloisImages.LatticeIsogenies.Multipliers
public import P.EllipticGaloisImages.LatticeIsogenies.LatticePos
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP

@[expose] public section

namespace Corollaries

theorem multipliersEqAdd {L₁ L₂ : PeriodPair} {ω : ℂ}
    (hω : ∀ γ ∈ multipliersInProof L₁ L₁, ∃ a b : ℤ, γ = a + b * ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multipliersInProof L₁ L₂) (hValueNeZero_43 : β₀ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ β ∈ multipliersInProof L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀ := by
  obtain ⟨L', hL', -⟩ := latticeEqWeierstrassP L₂ hValueNeZero_43
  obtain ⟨N, hN, hNlt⟩ := latticePos (L := L₁) (L' := L') fun z hz ↦
    (hL' z).mpr (hβ₀ z hz)
  refine ⟨N, hN, fun β hβ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hω (N * β / β₀) fun z hz ↦ by
    have hmem : β * z / β₀ ∈ L'.lattice := (hL' _).mpr (by
      rw [mul_div_cancel₀ _ hValueNeZero_43]; exact hβ z hz)
    have := hNlt _ hmem
    rwa [show (N : ℂ) * β / β₀ * z = N * (β * z / β₀) by ring]
  refine ⟨a, b, ?_⟩
  rw [← hab]
  field_simp

end Corollaries
