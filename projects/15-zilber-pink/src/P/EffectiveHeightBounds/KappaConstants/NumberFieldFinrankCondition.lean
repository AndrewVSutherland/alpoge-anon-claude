module
public import P.EffectiveHeightBounds.FormHeights.InfiniteNorm

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {F : Type} [Field F] [NumberField F]

def maxHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  max 1 (⨆ f : Fin q, ⨆ i : Fin N, ⨆ j : Fin N, house ((B f i j : 𝓞 F) : F))

def arithmeticRoth_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N) (x : Fin N → F) : F :=
  ∑ j : Fin N, ((B f i j : 𝓞 F) : F) * x j

def logDiscr_6 {q N : ℕ} (T : Finset (FinitePlace F)) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (idealAbsNorm T) + Real.log (maxHouse B)

def NumberFieldFinrankCondition_19 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (IsUnitSubmonoidCondition N q d t u : ℝ) * logDiscr_6 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def logDiscr_18 {N : ℕ} (B : Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse fun _ : Fin 1 => B)

def NumberFieldFinrankCondition_239 (naturalInProof_88 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N D t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = D → ∀ (σ : F →+* ℂ)
    (B : Matrix (Fin N) (Fin N) (𝓞 F)), B.det ≠ 0 →
  ∀ (y : Fin (N - 1) → Fin N → ℤ), LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
  ∀ (c : Fin N → ℝ) (J : ℝ), (∀ i, c i ≤ 1) → ∑ i, c i ≤ -(1 / ((t : ℝ) + 1)) →
    (∀ i b, ‖σ (arithmeticRoth_3 (fun _ : Fin 1 => B) 0 i fun j => (y b j : F))‖ ≤ Real.exp (c i * J)) →
    (naturalInProof_88 N D t u : ℝ) * logDiscr_18 B ≤ J →
    ∃ ξ : Fin N → ℤ, ξ ≠ 0 ∧ (∀ b, ξ ⬝ᵥ y b = 0) ∧ Real.log (arithmeticRoth_4 ξ) ≤ J / ((u : ℝ) + 1)

end Arithmetic.Roth.Subspace
