module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition5

@[expose] public section

namespace Arithmetic.AbelianHeights

open Matrix

theorem hEHprop : ArithmeticAbelianHeightsCondition_66 := by
  intro hB hE liftInProof_39 hInj hJImpl g
  obtain ⟨K, hK, hEImpl⟩ := hE g
  refine ⟨K, hK, fun M hM hdivImpl τ τ' hτ hτ' hprop => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ hdivImpl
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ hdivImpl
  have isOfFinAddOrderInProof_6 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hprop
  obtain ⟨R, b, hF'⟩ := liftInProof_39 g τ τ' hτ hτ' (hEImpl M hM hKM τ τ' hτ hτ' isOfFinAddOrderInProof_6)
  have hlab : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ elimCexp τ M p q + b =
      elimCexp τ' M p q + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (elimCexp τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := isOfFinAddOrderInProof_6 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hJImpl g M τ τ' R b hM h2 hτ hτ' hF' hlab

end Arithmetic.AbelianHeights
