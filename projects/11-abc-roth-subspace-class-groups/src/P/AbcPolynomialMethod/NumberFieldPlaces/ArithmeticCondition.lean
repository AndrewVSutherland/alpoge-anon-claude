import P.AbcPolynomialMethod.NumberFieldPlaces.ElimPadicNorm
import P.AbcPolynomialMethod.NumberFieldPlaces.CharZeroDerivationCondition
import P.AbcPolynomialMethod.VanishingRuleSystems.Point

section

noncomputable section
namespace ExplicitBounds.PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition
open NumberField Module AbcStatement Filter MvPolynomial

def NumberFieldAlgebraMapCondition : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧
    ∀ x y : F, 0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧
    ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def CharZeroIntermediateFieldCondition_6 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → ExplicitBounds.DerivationCharZeroTheory.DetIdentityCondition κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def CharZeroInfinitePlaceCondition : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (j : K₀ →+* K)
  (infinitePlaceInProof : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀)
  (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infinitePlaceInProof T₀ → (∀ x ∈ infinitePlaceInProof, j x ∈ κ) →
    ExplicitBounds.DerivationCharZeroTheory.DetIdentityCondition infinitePlaceInProof D₀ T₀ → ExplicitBounds.DerivationCharZeroTheory.DetIdentityCondition κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def FinitePlacePrimesCondition : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = elimPadicNorm (some (e w)) x

open Classical in
def PrimesLogCondition_11 : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ),
  (∀ β k, u β k ≠ 0) → ∀ b : Option Nat.Primes → B, ∃ a b', Arithmetic.V.infinitePlaceMult j u a b' = ∑ᶠ w,
    (Real.log (elimPadicNorm w (j (b w))) - w.elim 0 fun q => if ∃ k,
        elimPadicNorm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def DualConditionCondition_2 : Prop := Arithmetic.V.DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroIntermediateFieldCondition_6 ∧ CharZeroInfinitePlaceCondition
def ArithmeticCondition_243 : Prop := FinitePlacePrimesCondition → PrimesLogCondition_11

end ExplicitBounds.PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition
