module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma evalIdentity_151 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P z = eval (fun c => θ c z) (P.map f) := by
  rw [eval_map, coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P

private lemma evalIff_65 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ) ↔
      ∀ z, eval (fun c => θ c z) (P.map f) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  simp only [evalIdentity_151, Pi.zero_apply]

theorem fIdentityHconj : ArithmeticAbelianHeightsCondition_139 := by
  intro hcyc fIdentity g M hM hconj τ hτ L _ _ i y hy hζ F _ _ ρ hρ s k hk mulIdentity_8 σ hσ
  obtain ⟨φ, hφ⟩ := fIdentity L i s
  obtain ⟨ζ₁, hζ₁⟩ := (hcyc M hM L i s hζ).1
  have hCardEqMulLeMul : φ (expInProof_17 M 1) = expInProof_17 M k := by
    rw [← hζ₁, hφ, mulIdentity_8 ζ₁ hζ₁]
  obtain ⟨τ', κ', hτ', mvPolynomialInProof_1019, hrel⟩ := hconj φ k hk hCardEqMulLeMul σ hσ τ hτ
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ := hy
  have hcomp : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  refine ⟨τ', κ' * φ infinitePlaceInProof, hτ', ?_, ?_⟩
  · ext P
    rw [hρ, idealMvPolynomial_3, idealMvPolynomial_7, evalIff_65,
      evalIff_65, hrel, map_map, hcomp]
  · rw [mvPolynomialInProof_1019, hInfinitePlaceNonneg]
    funext c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ, mul_assoc]

end Arithmetic.AbelianHeights
