module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence

open AbcStatement Real Module Matrix
open scoped Classical

def CorollariesCondition_34 : Prop := NumberFieldWeierstrassCurveCondition_16 (10 ^ 700) 120 ∧ NumberFieldWeierstrassCurveCondition_33 (10 ^ 700) 120

variable {p : ℕ}

noncomputable def elimCexp (Λ : PeriodPair) (a : Fin 2 → ZMod p) : ℂ :=
  ((a 0).val * Λ.ω₁ + (a 1).val * Λ.ω₂) / p

noncomputable def hermiteInProof_3 [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * ∏ i, Λ.weierstrassP (z i + elimCexp Λ (m i))

noncomputable def iteratedDerivInProof [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (v : Fin 2 → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (fun t : ℂ => hermiteInProof_3 Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0

def SubmoduleInfinitePlaceLamNormLeData (Λ : PeriodPair) : Prop := ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ ∧ |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2

def LatticeCondition_6 (Λ : PeriodPair) : Prop :=
  ∀ α : ℂ, (∀ ω ∈ Λ.lattice, α * ω ∈ Λ.lattice) → ∃ n : ℤ, α = n

def PrimeIsAlgClosedCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → LatticeCondition_6 Λ → c ≠ 0 →
    (∀ a ∈ A, ∀ m, c (m + a) = c m) → 1 ≤ T → (∀ v, ∀ k < 10 * T, iteratedDerivInProof Λ c v k = 0) →
      Nat.card A * T ^ 2 ≤ (300 * p ^ 2) ^ 2 ∨ ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
        max (ν 0).natAbs (ν 1).natAbs ^ 2 *
          {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2

def PrimePeriodPairCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (N T : ℕ) (l : ℝ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 3 ≤ p → 10 ^ 8 ≤ l → SubmoduleInfinitePlaceLamNormLeData Λ →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ‖Λ.ω₁‖⁻¹ ≤ exp (l / 100) → (p : ℝ) ≤ exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 →
    N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N → (∀ i m, c i (m + 1) = c i m) → (∀ i m, ‖c i m‖ ≤ exp l) →
    (∀ b : Fin N → ℤ, (∀ i, |b i| ≤ 2 ^ T) → ∀ a ≤ T, ∀ k < T,
      iteratedDerivInProof Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k = 0 ∨
        exp (-(l ^ 2 * T / 10)) ≤ ‖iteratedDerivInProof Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k‖) →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ ∀ v, ∀ k < T, iteratedDerivInProof Λ (∑ i, (b i : ℂ) • c i) v k = 0

abbrev AlgebraicImpl : Type := algebraicClosure ℚ ℂ

noncomputable def elimCexp_2 (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : ℂ :=
  elimCexp Λ h + elimCexp Λ a

def AlgebraicZModCondition (L : IntermediateField ℚ AlgebraicImpl) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 ∧ ((j : AlgebraicImpl) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3 ∧
  (∃ u v : L, ((u : AlgebraicImpl) : ℂ) = Λ.g₂ ∧ ((v : AlgebraicImpl) : ℂ) = Λ.g₃) ∧
  ∃ x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicImpl,
    (∀ h a, (x h a : ℂ) = Λ.weierstrassP (elimCexp_2 Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (elimCexp_2 Λ h a)) ∧
    ∀ σ ∈ L.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ h a,
      σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def matrixZMod_6 (ν : Fin 2 → ZMod p) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) := {a | ∃ t : ZMod p, ν ᵥ* a = t • ν}

def matrixZMod_20 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  {a | ∃ s t : ZMod p, a = s • 1 + t • J}

def MatrixZModCondition_5 (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  (∃ ν, ν ≠ 0 ∧ A = matrixZMod_6 ν) ∨ ∃ J, TraceZModCondition J ∧ A = matrixZMod_20 J

noncomputable def evalIff (d : ℕ) (h : ℝ) (p : ℕ) : ℝ := 10 ^ 8 + 10 ^ 4 * d * (h + log p + 1)

def PrimeIntermediateFieldCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), SubmoduleInfinitePlaceLamNormLeData Λ → LatticeCondition_6 Λ →
    MatrixZModCondition_5 A → AlgebraicZModCondition L j Λ A → (p : ℝ) ≤ evalIff (finrank ℚ L) (ht j) p ^ 30

end Corollaries.EllipticTranscendence
