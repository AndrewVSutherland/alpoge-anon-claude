module
public import Mathlib

@[expose] public section

namespace Arithmetic.V.DerivationCharZeroTheory

section Defs
variable {K : Type} [Field K] [CharZero K]

def ArithmeticCondition_47 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def ArithmeticCondition_24 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def matrixDet {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def DetIdentityCondition (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K) (T : ι → K) : Prop :=
  (∀ i, ArithmeticCondition_24 κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0
end Defs

def CharZeroIntermediateFieldCondition_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) [DecidableEq ι]
  (T : ι → K), IsTranscendenceBasis κ T → ∃ D : ι → Derivation ℚ K K, DetIdentityCondition κ D T

def CharZeroIntermediateFieldCondition_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (L : Type) [Field L] [CharZero L]
  [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T → ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) →
  (∀ i, d (T i) = 0) → d = 0

def CharZeroValuationCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → d q = 0 → ∀ x : K, v (d x / x) ≤ 1

def FamAlgebraicIndependentCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T ∧ (∀ a ∈ A, IsIntegral (Algebra.adjoin κ (Set.range T)) a) ∧
    ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ

def CharZeroIntermediateFieldCondition_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T → ∀ ρ : K,
  ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧ (∀ b ∈ B, v b ≤ 1) ∧
    ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

def CharZeroIntermediateFieldCondition_14 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) ∧ ρ ∉ O ∧
    ∀ δ, ArithmeticCondition_47 κ δ → ∃ E, ArithmeticCondition_24 κ E ∧ ∀ x : K, (δ - E) x / x ∈ O

def CharZeroIntermediateFieldCondition_22 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K),
  (∀ a, ArithmeticCondition_47 κ (δ a)) → (∀ E, ArithmeticCondition_24 κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), matrixDet D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDet D (ξ ∘ B) / matrixDet D (ξ ∘ B₀)))
    (matrixDet (Sum.elim δ D) ξ / matrixDet D (ξ ∘ B₀))

def CharZeroDerivationCondition_11 : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K), matrixDet (Sum.elim δ D) ξ ≠ 0 →
  ∃ B₀ : Fin s → Fin c ⊕ Fin s, matrixDet D (ξ ∘ B₀) ≠ 0

def CharZeroIntermediateFieldCondition_11 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (aevalEqPolynomial : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → DetIdentityCondition κ D (ι ∘ T) →
  ∃ (c : ℕ) (e : Fin c ⊕ Fin s ≃ Fin n) (δ : Fin c → Derivation ℚ K K) (ψ : K), ψ ≠ 0 ∧ (∀ a, ArithmeticCondition_47 κ (δ a)) ∧
    ∀ u : Fin n → K₀, matrixDet (Sum.elim δ D) (ι ∘ u ∘ e) = ψ * ι (matrixDet aevalEqPolynomial u)

def CharZeroIntermediateFieldCondition_9 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) (y : ι → K) (ρ : K),
  IsIntegral (Algebra.adjoin κ (Set.range y)) ρ →
  ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A) (hρ : ρ ∈ A)
    (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
    (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) →
    w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m)

def CharZeroIntermediateFieldCondition_47 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → (⊤ : IntermediateField κ K).FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (aevalEqPolynomial : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → DetIdentityCondition κ D (ι ∘ T) → ∀ (β : Type) [Finite β] (u : β → Fin n → K₀),
  ∃ (ψ : K) (S G : Finset K) (N : ℕ), ψ ≠ 0 ∧ (∀ c ∈ S, c ∈ κ) ∧ S ⊆ G ∧
    ∀ A : Subring K, (∀ g ∈ G, g ∈ A) → ∀ (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → ∀ a, matrixDet aevalEqPolynomial (u a) ≠ 0 → ∃ (B : Fin s → Fin n) (x y : A),
        (x : K) = ψ * ι (matrixDet aevalEqPolynomial (u a)) ∧ (y : K) = matrixDet D (ι ∘ u a ∘ B) ∧ φ y ≠ 0 ∧
        w (φ x) ≤ N * m * w (φ y) ∧ (IsNonarchimedean w → w (φ x) ≤ m * w (φ y))

def ArithmeticCondition_526 : Prop := CharZeroIntermediateFieldCondition_5 → CharZeroValuationCondition_2 → FamAlgebraicIndependentCondition → CharZeroIntermediateFieldCondition_12 → CharZeroIntermediateFieldCondition_14

def ArithmeticCondition_474 : Prop := CharZeroIntermediateFieldCondition_14 → CharZeroIntermediateFieldCondition_22

def ArithmeticCondition_515 : Prop := CharZeroIntermediateFieldCondition_5 → CharZeroIntermediateFieldCondition_3 → CharZeroIntermediateFieldCondition_11

def ArithmeticCondition_518 : Prop := CharZeroIntermediateFieldCondition_3 → CharZeroIntermediateFieldCondition_22 → CharZeroDerivationCondition_11 → CharZeroIntermediateFieldCondition_11 → CharZeroIntermediateFieldCondition_9 → CharZeroIntermediateFieldCondition_47

theorem framesPlace (dual : CharZeroIntermediateFieldCondition_5) (ext : CharZeroIntermediateFieldCondition_3) (loc : CharZeroValuationCondition_2) (norm : FamAlgebraicIndependentCondition)
    (pole : CharZeroIntermediateFieldCondition_12) (minor : CharZeroDerivationCondition_11) (root : CharZeroIntermediateFieldCondition_9) (place : ArithmeticCondition_526) (arithmeticCondition_172 : ArithmeticCondition_474)
    (contraction : ArithmeticCondition_515) (frames : ArithmeticCondition_518) : CharZeroIntermediateFieldCondition_47 :=
  frames ext (arithmeticCondition_172 (place dual loc norm pole)) minor (contraction dual ext) root

end Arithmetic.V.DerivationCharZeroTheory
