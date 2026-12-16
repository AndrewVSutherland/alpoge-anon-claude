import P.AbcPolynomialMethod.Specialization.ClsSplits

noncomputable section

namespace ExplicitBounds.PadicValRatPadicValNatTheory

open NumberField

def NumberFieldIsGaloisCondition_25 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : SharpInequalityReduction.heightOneSpectrum_3 L) (q : ℕ)
    (y : L), SharpInequalityReduction.AlgebraMapDefsCondition w q → (∀ h, SharpInequalityReduction.ExplicitBoundsDimConditionCondition_2 w h → h y = y) →
    ∃ n : ℤ, SharpInequalityReduction.clsInProof_2 w q y = n

def NumberFieldIsIntegralCondition_6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : SharpInequalityReduction.heightOneSpectrum_3 L) (q : ℕ) (v : ℤ) (y y' : L),
    SharpInequalityReduction.AlgebraMapDefsCondition w q → v ≠ 0 → y * y' = 1 →
    IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') →
    |SharpInequalityReduction.clsInProof_2 w q y| ≤ padicValInt q v

def NumberFieldPadicValRatCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : SharpInequalityReduction.heightOneSpectrum_3 L) (q : ℕ),
    SharpInequalityReduction.AlgebraMapDefsCondition w q →
    (∀ a : ℚ, a ≠ 0 → SharpInequalityReduction.clsInProof_2 w q (a : L) = padicValRat q a) ∧
    (∀ y y' : L, y ≠ 0 → y' ≠ 0 →
      SharpInequalityReduction.clsInProof_2 w q (y * y') =
        SharpInequalityReduction.clsInProof_2 w q y + SharpInequalityReduction.clsInProof_2 w q y') ∧
    ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ SharpInequalityReduction.clsInProof_2 w q y) ∧
      (w.valuation L y = 1 ↔ SharpInequalityReduction.clsInProof_2 w q y = 0)

def LamCondition_28 : Prop :=
  ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
    ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def ClsPrimesCondition_6 : Prop :=
  ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (matrixInProof_58 : Nat.Primes → ℕ), v ≠ 0 →
    (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matrixInProof_58 q ≤ 2 * padicValInt q v) →
    ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
      ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = Arithmetic.intLogHeight v ∧
      (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * Arithmetic.intLogHeight v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = matrixInProof_58 q

def PrimesPadicValIntCondition_3 : Prop :=
  ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
    (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
    ∑ q ∈ Ps, Real.log (q : ℕ) ≤ Arithmetic.intLogHeight v / A + Arithmetic.intLogHeight E + δ ^ 2

end ExplicitBounds.PadicValRatPadicValNatTheory
