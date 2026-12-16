import P.AbcPolynomialMethod.NumberFieldAbcTriples.InrInl
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic

def kappa3 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def logDiscr_4 (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (kappa3 d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def subgroupInProof_22 {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (inrCarrier j i))

def NumberFieldFinrankCondition_139 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ :
      F) - x w| ≤ Real.exp (logDiscr_4 F d)

def NumberFieldFinrankCondition_73 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (logDiscr_4 F d)

def NumberFieldFinrankCondition_127 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr_4 F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def NumberFieldFinrankCondition_58 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) :
        F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, modularFormCard.varLocalHeight (A g) ≤ ((d : ℝ) + 2) * ∑ g', modularFormCard.varLocalHeight (V g') + Arithmetic.intLogHeight x + ((Fintype.card ι : ℝ) +
          1) * logDiscr_4 F d

def LinearIndependentSubgroupCondition : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, subgroupInProof_22 y j = μ * ξ j

def NumberFieldAffineHeightCondition_3 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ affineHeight ξ ≤ ((N : ℝ) - 1) * affineHeight (![ξ j₁, ξ j₂] : Fin 2 → F)

def NumberFieldFinrankCondition_64 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (jjImpl : ℕ), jjImpl ≤ d ∧ M₀ ≠ 0 ∧ Arithmetic.intLogHeight M₀ ≤ logDiscr_4 F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (jjImpl : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], modularFormCard.varLocalHeight x ≤ affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + logDiscr_4 F d) ∧
      modularFormCard.varLocalHeight g ≤ max (modularFormCard.varLocalHeight ξ₁) (modularFormCard.varLocalHeight ξ₂) + logDiscr_4 F d ∧
      (d : ℝ) * affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - logDiscr_4 F d ≤ Real.log |(Algebra.norm ℤ cc
          : ℝ)|

def NumberFieldFinrankCondition_88 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    Arithmetic.intLogHeight (Algebra.norm ℤ x) ≤ (d : ℝ) * modularFormCard.varLocalHeight x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * modularFormCard.varLocalHeight x) ≤ Real.log (w (x : F)))

end ExplicitBounds.SubspaceTheorem
