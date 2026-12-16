import P.TranscendenceValuations.MordellLangCurves.IsAlgClosedCharZeroCondition
set_option autoImplicit false

namespace GrpLeadingCoeffNeZeroTheory
open FunctionFieldHeights

def CardNatAbsCondition (σ : ℕ) (a : AlgebraicClosureCarrier) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure DataImpl (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  d : ι → ℕ
  f : ∀ i, MvPolynomialIsHomogeneousAlgebraic 1 (d i)
  x : ι → Fin 2 → AlgebraicClosureCarrier
  W : Set (MvPolynomial (ι × Fin 2) AlgebraicClosureCarrier)
  card : Fintype.card ι ≤ σ
  deg : ∀ i, 2 ≤ d i ∧ d i ≤ σ
  map : ∀ i j m, CardNatAbsCondition σ (((f i).F j).coeff m)
  point : ∀ i, x i ≠ 0 ∧ ∀ j, CardNatAbsCondition σ (x i j)
  formsImpl : ∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, CardNatAbsCondition σ (A.coeff m)

def DataImpl.evalInProof_9 {σ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (D : DataImpl σ ι) : Set (ι → ℕ) :=
  {n | ∀ A ∈ D.W, MvPolynomial.eval (fun p => (D.f p.1).existsSubmoduleAnalyticAt (D.x p.1) (n p.1) p.2) A = 0}

def ArithmeticCondition : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : DataImpl σ ι) (n : ℕ), ack 20 σ ≤ n →
  ((fun _ => n) ∈ D.evalInProof_9 ↔ (fun _ => n + (ack 20 σ).factorial) ∈ D.evalInProof_9)

def PrimeNeZeroCondition : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : DataImpl σ ι), ∀ n ∈ D.evalInProof_9,
  ∃ (n₀ : ι → ℕ) (V : Finset (ι → ℕ)), (∀ i, n₀ i ≤ ack 30 σ) ∧ (∀ v ∈ V, ∀ i, v i ≤ ack 30 σ) ∧
    (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ n ∈ GrpAlgebraicClosureTheory.coneImpl n₀ V ∧ GrpAlgebraicClosureTheory.coneImpl n₀ V ⊆ D.evalInProof_9

end GrpLeadingCoeffNeZeroTheory
