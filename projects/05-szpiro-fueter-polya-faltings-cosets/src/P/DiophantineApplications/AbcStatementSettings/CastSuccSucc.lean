module
public import P.BombieriLangHeights.ExplicitHeights.Tangent
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.FilterCondition

open AbcStatement MvPolynomial Module

structure PrimeWittVectorCondition (R : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  x : Fin (R + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ i, x i ≠ 0
  hIntermediateFieldEqTop : IntermediateField.adjoin ℚ (Set.range x) = ⊤

attribute [instance] PrimeWittVectorCondition.field PrimeWittVectorCondition.charZero

variable {R : ℕ}

def PrimeWittVectorCondition.CardFilterCardCondition (Q : PrimeWittVectorCondition R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ G : MvPolynomial (Fin (R + 1)) ℚ, (∀ v ∈ T, aeval v G = 0) → aeval Q.x G = 0

def PrimeWittVectorCondition.OverValuationCondition_2 (Q : PrimeWittVectorCondition R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ A : Subalgebra ℚ Q.K, A.FG → ∀ hA : ∀ i, Q.x i ∈ A,
    {v ∈ T | ¬ ∃ φ : A →ₐ[ℚ] F, ∀ i, φ ⟨Q.x i, hA i⟩ = v i}.Finite

def PrimeWittVectorCondition.abcStatementPair (Q : PrimeWittVectorCondition R) (n : ℕ) (aevalEqPolynomial : Basis (Fin n) Q.K (Derivation ℚ Q.K Q.K)) : Pair where
  K := Q.K
  M := R
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  hIntermediateFieldEqTop := Q.hIntermediateFieldEqTop
  n := n
  aevalEqPolynomial := aevalEqPolynomial
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def algebraicIndependentIdentity {K : Type} [Field K] [CharZero K] {ι : Type} {n k : ℕ} (x : ι → K) (aevalEqPolynomial : Fin n → Derivation ℚ K K)
    (e : Fin k → ι) (I : Fin (n + 1) → Fin k) : K :=
  matrixCons_2 (x ∘ e) (fun j i => aevalEqPolynomial j (x (e i))) I

def algebraMapIdentity_9 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : Fin (k + 2) → F :=
  Fin.cons (α := fun _ => F) 1 (Fin.snoc (α := fun _ => F) z θ)

def castSuccSucc_2 {k : ℕ} (l : Fin k) : Fin (k + 2) := l.castSucc.succ

theorem arithmeticAmpleCotangentEq {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) (l : Fin k) :
    algebraMapIdentity_9 z θ (castSuccSucc_2 l) = z l := by
  simp [algebraMapIdentity_9, castSuccSucc_2]

theorem oneIdentity_353 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : algebraMapIdentity_9 z θ 0 = 1 := by
  simp [algebraMapIdentity_9]

theorem lastIdentity_9 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : algebraMapIdentity_9 z θ (Fin.last (k + 1)) = θ := by
  rw [← Fin.succ_last]
  simp [algebraMapIdentity_9]

end Arithmetic.AmpleCotangent.FilterCondition
