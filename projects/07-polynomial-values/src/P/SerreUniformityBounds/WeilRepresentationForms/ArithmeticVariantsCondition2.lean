module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries AbcStatement UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def polynomialMvPolynomial_14 (k : ℕ) (f : ℍ → ℂ) : ℍ × ℂ → ℂ := fun x => x.2 ^ k * f x.1

noncomputable def arithmeticVariants_13 (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) : ℍ × ℂ → ℂ :=
  fun x => F (γ • x.1, x.2 / (((γ 1 0 : ℤ) : ℂ) * (x.1 : ℂ) + ((γ 1 1 : ℤ) : ℂ)))

noncomputable def elimModularForm {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : ι ⊕ Fin 2 → ℍ × ℂ → ℂ :=
  Sum.elim (fun i => polynomialMvPolynomial_14 (k i) (g i)) ![polynomialMvPolynomial_14 4 ModularForm.E₄, polynomialMvPolynomial_14 6 ModularForm.E₆]

noncomputable def subalgebraInProof_54 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : Subalgebra ℂ (ℍ × ℂ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (elimModularForm k g))

noncomputable def subalgebraInProof_90 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) : subalgebraInProof_54 k g :=
  ⟨elimModularForm k g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

def SubgroupMulSemiringActionCondition : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (B : Type) [CommRing B] [Algebra ℂ B] [MulSemiringAction G B]
    [SMulCommClass G ℂ B] (φ ψ : B →ₐ[ℂ] ℂ), H.FiniteIndex → (∀ h ∈ H, ∀ b : B, h • b = b) →
    (∀ b : B, (∀ g : G, g • b = b) → φ b = ψ b) → ∃ g : G, ∀ b, φ (g • b) = ψ b

def ModularFormMvPolynomialCondition_2 : Prop :=
  ∀ (w : ℕ) (f : ModularForm 𝒮ℒ w), ∃ P : MvPolynomial (Fin 2) ℂ, P.IsWeightedHomogeneous ![4, 6] w ∧
    ∀ τ, f τ = MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P

def ModularFormGammaCondition_4 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    ∀ F ∈ subalgebraInProof_54 k (fun i => g i), ∀ γ : SL(2, ℤ),
      arithmeticVariants_13 γ F ∈ subalgebraInProof_54 k (fun i => g i) ∧ (γ ∈ Gamma N → arithmeticVariants_13 γ F = F)

def ModularFormGammaCondition_3 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ subalgebraInProof_54 k (fun i => g i), (∀ γ : SL(2, ℤ), arithmeticVariants_13 γ F = F) →
      ∃ (W : ℕ) (f : ∀ w : ℕ, ModularForm 𝒮ℒ w), ∀ x : ℍ × ℂ,
        F x = ∑ w ∈ Finset.range (W + 1), x.2 ^ w * f w x.1

def ModularFormGammaCondition_5 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ subalgebraInProof_54 k (fun i => g i), (∀ γ : SL(2, ℤ), arithmeticVariants_13 γ F = F) →
      F ∈ Algebra.adjoin ℂ {polynomialMvPolynomial_14 4 ModularForm.E₄, polynomialMvPolynomial_14 6 ModularForm.E₆}

def ArithmeticVariantsCondition_94 : Prop := ModularFormMvPolynomialCondition_2 → ModularFormGammaCondition_3 → ModularFormGammaCondition_5

def ModularFormGammaCondition_2 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ P : MvPolynomial (ι ⊕ Fin 2) ℂ, MvPolynomial.aeval (elimModularForm k fun i => g i) P = 0 →
      MvPolynomial.aeval (elimModularForm k fun i => g i)
        (MvPolynomial.rename (Sum.map u id) (P.map (σ : ℂ →+* ℂ))) = 0

def ModularFormGammaCondition_6 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι) (τ : ℍ) (μ : ℂ), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∃ ψ : subalgebraInProof_54 k (fun i => g i) →ₐ[ℂ] ℂ,
      (∀ i, ψ (subalgebraInProof_90 k (fun i => g i) (.inl (u i))) = σ (μ ^ k i * g i τ)) ∧
      ψ (subalgebraInProof_90 k (fun i => g i) (.inr 0)) = σ (μ ^ 4 * ModularForm.E₄ τ) ∧
      ψ (subalgebraInProof_90 k (fun i => g i) (.inr 1)) = σ (μ ^ 6 * ModularForm.E₆ τ)

def ArithmeticVariantsCondition_63 : Prop := ModularFormGammaCondition_2 → ModularFormGammaCondition_6

def ArithmeticVariantsCondition_72 : Prop := SubgroupMulSemiringActionCondition → ModularFormGammaCondition_4 → ModularFormGammaCondition_5 → ModularFormGammaCondition_6 → ModularFormGammaCondition

end Arithmetic.Variants.ModularFormHeights
