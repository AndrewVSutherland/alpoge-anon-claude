module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem modularFormDenomEq (g : SL(2, ℤ)) (τ : ℍ) : modularFormDiscriminant (g • τ) = modularFormDiscriminant τ := by
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hE : ModularForm.E₄ (g • τ) = denom g τ ^ (4 : ℤ) * ModularForm.E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hg τ
  have hΔ : ModularForm.discriminant (g • τ) = denom g τ ^ (12 : ℤ) * ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hg τ
  have hd : denom g τ ≠ 0 := denom_ne_zero g τ
  have h0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  simp only [modularFormDiscriminant, hE, hΔ]
  field_simp

end Corollaries
