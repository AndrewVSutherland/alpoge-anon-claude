module
public import P.EffectiveHeightBounds.KappaConstants.NumberFieldFinrankCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {F : Type} [Field F] [NumberField F]

def logDiscr_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse B)

def logIdeal_3 {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, (((∑ i, a v i) - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def logIdeal_7 {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def NumberFieldFinrankCondition_25 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def NumberFieldFinrankCondition_148 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def kappa30 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  IsUnitSubmonoidCondition N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2

def ArithmeticRothCondition_13 : Prop := ∀ IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, NumberFieldFinrankCondition_148 IsUnitSubmonoidCondition → NumberFieldFinrankCondition_25 (kappa30 IsUnitSubmonoidCondition)

def univSup_6 {N : ℕ} (r : ℕ) (a : Fin N → ℕ) : ℕ :=
  if Finset.univ.sup a ≤ r ^ 2 then 1 else Finset.univ.sup a / r

def univSup_8 {N : ℕ} (r : ℕ) (a : Fin N → ℕ) (i : Fin N) : ℕ := a i / univSup_6 r a

def UnivSupCondition_4 : Prop :=
  ∀ (N r : ℕ) (a : Fin N → ℕ), 2 ≤ r →
    (∀ i, univSup_8 r a i ≤ r ^ 2) ∧
    ((∑ i, a i : ℕ) : ℝ) - 1 - ((N : ℝ) + 1) * (∑ i, a i : ℕ) / r ≤
      (univSup_6 r a : ℝ) * (((∑ i, univSup_8 r a i : ℕ) : ℝ) - 1) ∧
    1 ≤ univSup_6 r a ∧ (1 ≤ ∑ i, a i → univSup_6 r a ≤ ∑ i, a i)

def arithmeticRoth_26 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  IsUnitSubmonoidCondition N q d (2 * t + 1) u + 2 * (t + 1)

def ArithmeticRothCondition_22 : Prop := ∀ IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, NumberFieldFinrankCondition_25 IsUnitSubmonoidCondition → NumberFieldFinrankCondition_19 (arithmeticRoth_26 IsUnitSubmonoidCondition)

def ArithmeticRothCondition_14 : Prop :=
  ∀ (N d r : ℕ) (l s₃ Δ J : ℝ) (ι : Type) [Fintype ι] (a : ι → Fin N → ℕ) (logLeNatAbs : ι → ℝ), 2 ≤ r →
    0 ≤ l → 0 ≤ s₃ → 0 < Δ → 0 ≤ J → (∀ P, 0 ≤ logLeNatAbs P) → 24 * (N : ℝ) * (N + 1) ≤ Δ * r →
    ∑ P, ((∑ i, a P i : ℕ) : ℝ) * logLeNatAbs P ≤ 6 * (d : ℝ) * N * J →
    l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * logLeNatAbs P - l * d * Δ * J / 4 - 6 * (d : ℝ) * N * s₃ * J ≤
      ∑ P, max 0 (l * (((∑ i, univSup_8 r (a P) i : ℕ) : ℝ) - 1) - s₃) * (univSup_6 r (a P) : ℝ) * logLeNatAbs P

end Arithmetic.Roth.Subspace
