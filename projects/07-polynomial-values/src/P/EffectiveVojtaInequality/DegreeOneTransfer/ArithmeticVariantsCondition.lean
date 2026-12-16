module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

def NumberFieldInfinitePlaceCondition_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def NumberFieldInfinitePlaceCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

def NumberFieldIdealCondition_20 : Prop := ∀ (F φ : Type) [Field F] [NumberField F] [Finite φ] (I : Ideal (𝓞 F)) (x : φ → 𝓞 F),
  (∀ f, x f ∈ I ∧ x f ≠ 0) → ∀ b : FinitePlace F → φ,
    Real.log (Ideal.absNorm I) ≤ -∑ᶠ w : FinitePlace F, Real.log (w (x (b w) : F))

def NumberFieldIdealCondition_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)) (u : 𝓞 F), u ∈ I → u ≠ 0 →
  ∀ S : Set (FinitePlace F), (∀ w ∈ S, ∃ x ∈ I, w (x : F) = 1) →
    -∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) ≤
      intLogHeight (Algebra.norm ℤ u) - Real.log (Ideal.absNorm I)

def NumberFieldIdealCondition_28 : Prop := ∀ (F ζ : Type) [Field F] [NumberField F] [Fintype ζ] (z : ζ → F),
  ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (∀ x ∈ I, ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i) ∧
    Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
    ∀ w : FinitePlace F, (∀ i, w (z i) ≤ 1) → ∃ x ∈ I, w (x : F) = 1

def NumberFieldFinrankCondition_311 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
    K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
      ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * logDiscr F

def NumberFieldFinrankCondition_333 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), logDiscr F ≤ H → (∀ i, ht (z i) ≤ H) →
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧ varLocalHeight n ≤ K * H ∧
      -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤ K * logDiscr F

def NumberFieldFinrankCondition_308 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (H : ℝ), L₀ ≠ 0 → logDiscr F ≤ H → varLocalHeight L₀ ≤ H →
    ∃ U M x : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ varLocalHeight U ≤ K * H ∧ varLocalHeight M ≤ K * logDiscr F ∧
      x ∈ Ideal.span (insert L₀ (Set.range L)) ∧ M * L₀ = U * x ∧
      intLogHeight (Algebra.norm ℤ L₀) - Real.log (Ideal.absNorm (Ideal.span (insert L₀ (Set.range L)))) ≤
        intLogHeight (Algebra.norm ℤ U) + K * logDiscr F

def NumberFieldFinrankCondition_373 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (x : 𝓞 F) (H : ℝ), L₀ ≠ 0 → logDiscr F ≤ H → varLocalHeight L₀ ≤ H →
    (∀ f, varLocalHeight (L f) ≤ H) → varLocalHeight x ≤ H → x ∈ Ideal.span (insert L₀ (Set.range L)) →
    ∃ (g : φ → 𝓞 F) (μ : 𝓞 F), x = ∑ f, g f * L f + μ * L₀ ∧ (∀ f, varLocalHeight (g f) ≤ K * H) ∧ varLocalHeight μ ≤ K * H

def NumberFieldFinrankCondition_366 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J T : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ), logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) → 0 ≤ T → T ≤ C * J →
    ∃ (n : φ → 𝓞 F) (w : φ → ζ → 𝓞 F) (y : φ → 𝓞 F) (ν ν' : ℝ),
      (∀ f, n f ≠ 0 ∧ varLocalHeight (n f) ≤ ν ∧ ∀ i, (w f i : F) = n f * z f i ∧ varLocalHeight (w f i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν') ∧ T ≤ ν ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ ∑ f, (y f : F) * n f ^ A / β f ≠ 0 ∧
      d * (ν' + A * ν) ≤
        ∑ v : InfinitePlace F, v.mult * (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) +
          N * logDiscr F

def ArithmeticVariantsCondition_95 : Prop := NumberFieldLogCondition_2 → NumberFieldIdealCondition_28
def ArithmeticVariantsCondition_89 : Prop := NumberFieldIdealCondition → NumberFieldIdealCondition_28 → NumberFieldFinrankCondition_311
def ArithmeticVariantsCondition_76 : Prop := NumberFieldMaxCondition → NumberFieldIdealCondition → NumberFieldIdealCondition_28 → NumberFieldIdealCondition_19 → NumberFieldFinrankCondition_333
def ArithmeticVariantsCondition_77 : Prop := NumberFieldMaxCondition → NumberFieldIdealCondition → NumberFieldFinrankCondition_308
def ArithmeticVariantsCondition_80 : Prop := NumberFieldMaxCondition → NumberFieldFinrankCondition_126 → NumberFieldFinrankCondition_373
def ArithmeticVariantsCondition_88 : Prop := NumberFieldMaxCondition → NumberFieldIdealCondition → NumberFieldInfinitePlaceCondition_11 → NumberFieldFinrankCondition_311 → NumberFieldFinrankCondition_366
def ArithmeticVariantsCondition_79 : Prop := NumberFieldMaxCondition → NumberFieldLogCondition_2 → NumberFieldInfinitePlaceCondition_11 → NumberFieldInfinitePlaceCondition_24 → NumberFieldIdealCondition_20 →
  NumberFieldFinrankCondition_333 → NumberFieldFinrankCondition_308 → NumberFieldFinrankCondition_373 → NumberFieldFinrankCondition_366 → NumberFieldFinrankCondition_10

theorem bGtResidue (product : NumberFieldInfinitePlaceCondition_24) (absNorm : NumberFieldIdealCondition_20) (submoduleInProof_325 : NumberFieldIdealCondition_19)
    (rootInProof : NumberFieldInfinitePlaceCondition_11) (ideal : ArithmeticVariantsCondition_95) (sized : ArithmeticVariantsCondition_89)
    (coprime : ArithmeticVariantsCondition_76) (quotient : ArithmeticVariantsCondition_77) (reduce : ArithmeticVariantsCondition_80)
    (infinite : ArithmeticVariantsCondition_88) (parts : ArithmeticVariantsCondition_79) : SubmoduleMatrixCoreCondition_5 := fun bGt finrankCastPos residue denominator =>
  parts bGt denominator rootInProof product absNorm (coprime bGt finrankCastPos (ideal denominator) submoduleInProof_325)
    (quotient bGt finrankCastPos) (reduce bGt residue)
    (infinite bGt finrankCastPos rootInProof (sized finrankCastPos (ideal denominator)))

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
