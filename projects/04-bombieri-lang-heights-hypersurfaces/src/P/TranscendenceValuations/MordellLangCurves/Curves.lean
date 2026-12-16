import Mathlib

namespace FunctionFieldHeights
open MvPolynomial
noncomputable section

abbrev AlgebraicClosureCarrier : Type := AlgebraicClosure ℚ

structure MvPolynomialIsHomogeneousAlgebraic (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier
  homogeneous : ∀ i, (F i).IsHomogeneous d
  hYEqZero : ∀ y : Fin (N + 1) → AlgebraicClosureCarrier, (∀ i, eval y (F i) = 0) → y = 0

variable {N d : ℕ}

def MvPolynomialIsHomogeneousAlgebraic.existsSubmoduleAnalyticAt (f : MvPolynomialIsHomogeneousAlgebraic N d) (x : Fin (N + 1) → AlgebraicClosureCarrier) (n : ℕ) : Fin (N + 1) → AlgebraicClosureCarrier :=
  (fun y i => eval y (f.F i))^[n] x

def MvPolynomialIsHomogeneousAlgebraic.arithmeticEqMvPolynomial (f : MvPolynomialIsHomogeneousAlgebraic N d) : MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier := (Matrix.of fun i j => pderiv j (f.F i)).det

def MvPolynomialIsHomogeneousAlgebraic.evalInProof_9 (f : MvPolynomialIsHomogeneousAlgebraic N d) (x : Fin (N + 1) → AlgebraicClosureCarrier) (W : Set (MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier)) : Set ℕ :=
  {n | ∀ A ∈ W, eval (f.existsSubmoduleAnalyticAt x n) A = 0}

def IsHomogeneousCondition_6 (W : Set (MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier)) : Prop := ∀ A ∈ W, ∃ m, A.IsHomogeneous m

def AevalTrdegCondition_2 (W : Set (MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L] (y : Fin (N + 1) → L) (b : Fin (N + 1)), y b = 1 →
    (∀ A ∈ W, aeval y A = 0) → Algebra.trdeg AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range y)) ≤ 1

def IsHomogeneousCondition_5 (S : Set ℕ) : Prop := ∃ T : Finset (ℕ × ℕ), S = {n | ∃ p ∈ T, ∃ j, n = p.1 + p.2 * j}

def ComputableIrreducibleCondition : Prop := ∀ (d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic 2 d), 2 ≤ d → ∀ x : Fin 3 → AlgebraicClosureCarrier, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin 3) AlgebraicClosureCarrier), IsHomogeneousCondition_6 W → IsHomogeneousCondition_5 (f.evalInProof_9 x W)

def CurvesImpl : Prop := ∀ (N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic N d), 2 ≤ d → ∀ x : Fin (N + 1) → AlgebraicClosureCarrier, x ≠ 0 →
  (f.evalInProof_9 x {f.arithmeticEqMvPolynomial}).Finite → ∀ W : Set (MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier), IsHomogeneousCondition_6 W → AevalTrdegCondition_2 W →
    IsHomogeneousCondition_5 (f.evalInProof_9 x W)

end
end FunctionFieldHeights
