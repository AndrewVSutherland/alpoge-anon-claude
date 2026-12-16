module
public import P.DiophantineApplications.AbcStatementSettings.CastSuccSucc

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.FilterCondition

open AbcStatement MvPolynomial Module

def CharZeroInfiniteCondition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    ∃ I : Ideal (MvPolynomial (Fin (R + 1)) ℚ), I.IsPrime ∧ {v ∈ T | ∀ G ∈ I, aeval v G = 0}.Infinite ∧
      ∀ G ∉ I, {v ∈ T | (∀ G' ∈ I, aeval v G' = 0) ∧ aeval v G = 0}.Finite

def IdealMvPolynomialCondition_116 : Prop :=
  ∀ (R : ℕ) (I : Ideal (MvPolynomial (Fin (R + 1)) ℚ)), I.IsPrime → X 0 - 1 ∈ I → (∀ i, X i ∉ I) →
    ∃ Q : PrimeWittVectorCondition R, ∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 ↔ G ∈ I

def CharZeroMvPolynomialCondition_68 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : PrimeWittVectorCondition R),
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 → ∀ v ∈ T, aeval v G = 0) →
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G ≠ 0 → {v ∈ T | aeval v G = 0}.Finite) →
      Q.OverValuationCondition_2 T

def CharZeroInfiniteCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    (∀ v ∈ T, v 0 = 1 ∧ ∀ i, v i ≠ 0) → ∃ T' ⊆ T, T'.Infinite ∧ ∃ Q : PrimeWittVectorCondition R, Q.CardFilterCardCondition T' ∧ Q.OverValuationCondition_2 T'

def ArithmeticAmpleCotangentCondition_7 : Prop := CharZeroInfiniteCondition → IdealMvPolynomialCondition_116 → CharZeroMvPolynomialCondition_68 → CharZeroInfiniteCondition_2

def CharZeroIntermediateFieldCondition_26 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∃ (n : ℕ) (_ : Basis (Fin n) K (Derivation ℚ K K)), n = 0 → Algebra.IsAlgebraic ℚ K

def CharZeroInfiniteCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : PrimeWittVectorCondition R), T.Infinite →
    Q.OverValuationCondition_2 T → ¬ Algebra.IsAlgebraic ℚ Q.K

def CharZeroBasisCondition_6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R n k : ℕ) (x : Fin (R + 1) → K) (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K))
    (e : Fin k → Fin (R + 1)) (b : Fin k), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → x (e b) = 1 →
    (∀ i, i ∉ Set.range e → IsAlgebraic ℚ (x i)) → ∃ I, algebraicIndependentIdentity x aevalEqPolynomial e I ≠ 0

def CharZeroDerivationCondition_38 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : ℕ) (x : Fin (R + 1) → K) (d : Derivation ℚ K K)
    (G : MvPolynomial (Fin (R + 1)) ℚ), d (aeval x G) = ∑ i, d (x i) * aeval x (pderiv i G)

def CharZeroDerivationCondition_41 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (a : K), IsAlgebraic ℚ a → d a = 0

def CharZeroAdjoinCondition_8 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (θ : F), Algebra.adjoin ℚ {θ} = ⊤ → ∀ (k : ℕ) (G : MvPolynomial (Fin k) F),
    ∃ G' : MvPolynomial (Fin (k + 2)) ℚ, ∀ z : Fin k → F,
      aeval (algebraMapIdentity_9 z θ) G' = eval z G ∧ ∀ l, aeval (algebraMapIdentity_9 z θ) (pderiv (castSuccSucc_2 l) G') = eval z (pderiv l G)

end Arithmetic.AmpleCotangent.FilterCondition
