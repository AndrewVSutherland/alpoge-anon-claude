import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial

variable {L : Type} [Field L]

noncomputable def mvPolynomialLeOne (G : L[X][X]) : ℕ := (Polynomial.Bivariate.swap G).natDegree

noncomputable def natDegreeInProof_2 (G : L[X][X]) : ℕ := G.natDegree

def box (p q : ℕ) : Set L[X][X] := {G | mvPolynomialLeOne G ≤ p ∧ natDegreeInProof_2 G ≤ q}

def polynomialEvalEval (G : L[X][X]) : Set (L × L) := {z | Polynomial.evalEval z.1 z.2 G = 0}

def IrreducibleSubmoduleCondition (m : ℕ) (submoduleInProof : L[X][X]) : Prop :=
  Irreducible submoduleInProof ∧ 1 ≤ mvPolynomialLeOne submoduleInProof ∧ mvPolynomialLeOne submoduleInProof ≤ m ∧ 1 ≤ natDegreeInProof_2 submoduleInProof ∧ natDegreeInProof_2 submoduleInProof ≤ m

end ProjectiveLineDynamics
