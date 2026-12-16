import P.TranscendenceValuations.MordellLangCurves.Curves
set_option autoImplicit false

namespace NatPairUnpairPairTheory
open FunctionFieldHeights

def CardNatAbsCondition (σ : ℕ) (a : AlgebraicClosureCarrier) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure DataImpl (σ : ℕ) where
  N : ℕ
  d : ℕ
  f : MvPolynomialIsHomogeneousAlgebraic N d
  x : Fin (N + 1) → AlgebraicClosureCarrier
  W : Set (MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier)
  dim : N ≤ σ
  deg : 2 ≤ d ∧ d ≤ σ
  map : ∀ j m, CardNatAbsCondition σ ((f.F j).coeff m)
  point : x ≠ 0 ∧ ∀ j, CardNatAbsCondition σ (x j)
  formsImpl : IsHomogeneousCondition_6 W
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, CardNatAbsCondition σ (A.coeff m)

def TopologicalSpaceMulActionCondition_5 (G : ℕ → ℕ) : Prop := ∀ (σ : ℕ) (D : DataImpl σ) (n : ℕ), G σ ≤ n →
  (n ∈ D.f.evalInProof_9 D.x D.W ↔ n + (G σ).factorial ∈ D.f.evalInProof_9 D.x D.W)

def ComputableNumberFieldCondition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ TopologicalSpaceMulActionCondition_5 G

end NatPairUnpairPairTheory
