import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap

namespace ExplicitAbelianVarieties

open NumberField Height Matrix Module Real GaloisIsCommMonObjOfIsProperOfTheory

def NumberFieldDimCondition_6 (g M d D A : ℕ) : Prop :=
  ∀ (K : snocLast) [NumberField K] (X : OverSpecGrpGaloisData K) (S : Finset (MatrixSubmoduleArithmeticAction K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ Pt X σ), finrank ℚ K ≤ d → dim X = g → (∀ w ∉ S, MvPolynomialSubtypeCondition X w) → OpensSurjSurjectiveData (U := U) t u →
    ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (8 * g) M L) (N : Matrix _ (Fin (dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def ComputableCondition_5 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  NumberFieldLogHeightCondition_4 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) → NumberFieldDimCondition_6 g M d (D (g + M + d)) (D (g + M + d) * A)

def NumberFieldDimCondition_3 (g M d k D A : ℕ) : Prop :=
  ∀ (K : snocLast) [NumberField K] (X : OverSpecGrpGaloisData K) (S : Finset (MatrixSubmoduleArithmeticAction K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ Pt X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, MvPolynomialSubtypeCondition X w) → OpensSurjSurjectiveData (U := U) t u → ThetaCharacteristics.K.subringMvPolynomial Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def ComputableCondition_13 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  NumberFieldLogHeightCondition_4 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    NumberFieldDimCondition_3 g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def DimCondition_3 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, NumberFieldDimCondition_6 g M d D A

def ComputableCondition_33 : Prop := ∃ (M : ℕ → ℕ) (D : ℕ → ℕ → ℕ), Computable M ∧ Computable₂ D ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d, NumberFieldDimCondition_6 g (M g) d (D g d) (D g d)

end ExplicitAbelianVarieties
