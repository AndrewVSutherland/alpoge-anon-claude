import P.EffectiveHeightBounds.KappaConstants.Kappa3
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.InrMulLeMulRight

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

def NumberFieldFinrankCondition_325 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceInProof_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (IsUnitSubmonoidCondition N q d t u : ℝ) * logDiscr_3 B ≤ J →
    (explicitBounds_41 N q t : ℝ) * Real.log (idealAbsNorm T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤
        J / ((u : ℝ) + 1)

def NumberFieldFinrankCondition_217 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    logIdeal_7 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceInProof_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (IsUnitSubmonoidCondition N q d t u : ℝ) * logDiscr_3 B ≤ J →
    (explicitBounds_41 N q t : ℝ) * Real.log (idealAbsNorm T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤
        J / ((u : ℝ) + 1)

def ExplicitBoundsCondition_17 : Prop := ∀ IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, NumberFieldFinrankCondition_217 IsUnitSubmonoidCondition → NumberFieldFinrankCondition_325 (kappa30 IsUnitSubmonoidCondition)

def arithmeticRothExplicitBounds (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  arithmeticRoth_26 IsUnitSubmonoidCondition N q d t u + explicitBounds_41 N q (2 * t + 1)

def ExplicitBoundsCondition_25 : Prop := ∀ IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, NumberFieldFinrankCondition_325 IsUnitSubmonoidCondition → NumberFieldFinrankCondition_19 (arithmeticRothExplicitBounds IsUnitSubmonoidCondition)

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
