module
public import P.DiophantineApplications.CurveFunctionFields.IsModel

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

def CoeffCondition_12 (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ i j, r < i + j → (G.coeff i).coeff j = 0

def CoeffCondition_23 (G : ℚ[X][X]) (A : ℝ) : Prop :=
  ∀ i j, ∃ c : ℤ, (G.coeff i).coeff j = c ∧ |(c : ℝ)| ≤ A

def exteriorPowerAlternatingMapLinear_3 (G : ℚ[X][X]) (r : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), ((G.coeff i).coeff (r - i) : ℝ) * u ^ (r - i) * v ^ i

def ArithmeticCondition_321 (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ u v : ℝ, (u, v) ≠ 0 → exteriorPowerAlternatingMapLinear_3 G r u v ≠ 0

def evalEvalInProof_2 (G : ℚ[X][X]) (X : ℝ) : Set (ℤ × ℤ) :=
  {p | |(p.1 : ℝ)| ≤ X ∧ |(p.2 : ℝ)| ≤ X ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def evalEvalInProof (G : ℚ[X][X]) (a b : ℤ) (N : ℝ) : Set (ℤ × ℤ) :=
  {p | a ≤ p.1 ∧ ((p.1 - a : ℤ) : ℝ) ≤ N ∧ b ≤ p.2 ∧ ((p.2 - b : ℤ) : ℝ) ≤ N ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def IrreducibleMapRingHomCondition (G : ℚ[X][X]) : Prop := Irreducible (G.map (mapRingHom (algebraMap ℚ ℂ)))

def AlgebraMapRangeCondition (G : ℚ[X][X]) (g : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K),
    Corollaries.Curves.IsModel G t y ∧ Corollaries.Curves.IsCurveFunctionField ℚ K ∧ Corollaries.Curves.functionFieldGenus ℚ K = g

def shift (G : ℚ[X][X]) (a b : ℚ) : ℚ[X][X] := (G.map (compRingHom (X + C a))).comp (X + C (C b))

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
