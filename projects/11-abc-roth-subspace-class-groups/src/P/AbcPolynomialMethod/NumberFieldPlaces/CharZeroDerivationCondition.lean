import Mathlib

section

namespace ExplicitBounds.DerivationCharZeroTheory

section Defs

variable {K : Type} [Field K] [CharZero K]

def ArithmeticCondition_47 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def ArithmeticCondition_24 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def matrixDet {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def DetIdentityCondition (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K)
    (T : ι → K) : Prop :=
  (∀ i, ArithmeticCondition_24 κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

end Defs

end ExplicitBounds.DerivationCharZeroTheory

namespace Arithmetic.V.DerivationCharZeroTheory

open ExplicitBounds.DerivationCharZeroTheory

def CharZeroIntermediateFieldCondition_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (ι : Type) [DecidableEq ι] (T : ι → K), IsTranscendenceBasis κ T →
    ∃ D : ι → Derivation ℚ K K, DetIdentityCondition κ D T

def CharZeroIntermediateFieldCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (L : Type) [Field L] [CharZero L] [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T →
    ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) → (∀ i, d (T i) = 0) → d = 0

def CharZeroIntermediateFieldCondition_12 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T →
  ∀ ρ : K, ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧
      x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
    (∀ b ∈ B, v b ≤ 1) ∧ ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

end Arithmetic.V.DerivationCharZeroTheory

namespace ExplicitBounds.DerivationCharZeroTheory

def CharZeroIntermediateFieldCondition_22 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K), (∀ a, ArithmeticCondition_47 κ (δ a)) →
  (∀ E, ArithmeticCondition_24 κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), matrixDet D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDet D (ξ ∘ B) / matrixDet D (ξ ∘ B₀)))
    (matrixDet (Sum.elim δ D) ξ / matrixDet D (ξ ∘ B₀))

def CharZeroDerivationCondition_11 : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ)
  (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K),
  matrixDet (Sum.elim δ D) ξ ≠ 0 → ∃ B₀ : Fin s → Fin c ⊕ Fin s, matrixDet D (ξ ∘ B₀) ≠ 0

end ExplicitBounds.DerivationCharZeroTheory

end
