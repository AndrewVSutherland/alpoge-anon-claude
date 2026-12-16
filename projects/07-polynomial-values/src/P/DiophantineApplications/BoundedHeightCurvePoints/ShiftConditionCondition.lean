module
public import P.DiophantineApplications.CurveFunctionFields.Shift

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial Matrix

def IrreducibleCoeffConditionCondition : Prop := ∀ (r : ℕ) (G H : ℚ[X][X]), Irreducible G → ¬ G ∣ H → CoeffCondition_12 G r →
  CoeffCondition_12 H r → {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 3 : ℕ)

def MatrixCastCondition_7 : Prop := ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (A : ℝ), 1 ≤ A → (∀ i k, |(M i k : ℝ)| ≤ A) →
  (∃ v : Fin N → ℚ, v ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0) →
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ M *ᵥ w = 0 ∧ ∀ k, |(w k : ℝ)| ≤ (N.factorial : ℝ) * A ^ N

def factorialInProof_171 (r : ℕ) : ℕ := 16 * r ^ 3 + ((r + 1) ^ 2).factorial + 2 * r * (r + 1) ^ 2

def NumberFieldIsGaloisCondition_3 : Prop := ∀ (r : ℕ) (G : ℚ[X][X]) (X : ℝ), Irreducible G → CoeffCondition_12 G r → 1 ≤ X →
  (factorialInProof_171 r : ℝ) < (evalEvalInProof_2 G X).ncard → ∃ c : ℚ, c ≠ 0 ∧
    CoeffCondition_23 (C (C c) * G) (factorialInProof_171 r * (X + 1) ^ factorialInProof_171 r)

def IrreducibleNatDegreeCondition_3 : Prop := ∀ G : ℚ[X][X], Irreducible G → 0 < G.natDegree →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K), Corollaries.Curves.IsModel G t y

def CorollariesCurvesCondition_27 : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  IrreducibleMapRingHomCondition G → Corollaries.Curves.IsModel G t y → ∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x

def CorollariesCurvesCondition_32 : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  Corollaries.Curves.IsModel G t y → (∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x) →
    Corollaries.Curves.IsCurveFunctionField ℚ K

def IrreducibleCondition : Prop := ∀ G : ℚ[X][X], IrreducibleMapRingHomCondition G → Irreducible G

def IrreducibleCoeffConditionCondition_2 : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ G : ℚ[X][X], Irreducible G → CoeffCondition_12 G r →
  (∃ g, 2 ≤ g ∧ AlgebraMapRangeCondition G g) → {p : ℤ × ℤ | G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}.encard ≤ B

def CoeffConditionExpCondition_2 : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), CoeffCondition_12 G r →
    CoeffCondition_23 G (Real.exp (A * J)) → Corollaries.Curves.IsModel G t y → Corollaries.Curves.IsCurveFunctionField ℚ K →
      Corollaries.Curves.functionFieldGenus ℚ K = 0 → ArithmeticCondition_321 G r → ((evalEvalInProof_2 G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def CoeffConditionExpCondition : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), CoeffCondition_12 G r →
    CoeffCondition_23 G (Real.exp (A * J)) → Corollaries.Curves.IsModel G t y → Corollaries.Curves.IsCurveFunctionField ℚ K →
      Corollaries.Curves.functionFieldGenus ℚ K = 1 → ((evalEvalInProof_2 G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def ShiftEvalEvalCondition : Prop := ∀ (G : ℚ[X][X]) (a b x y : ℚ), (shift G a b).evalEval x y = G.evalEval (x + a) (y + b)

def CoeffConditionShiftCondition : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (r : ℕ), CoeffCondition_12 G r → CoeffCondition_12 (shift G a b) r

def ShiftCondition_3 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ), IrreducibleMapRingHomCondition G → IrreducibleMapRingHomCondition (shift G a b)

def ShiftCondition_4 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (g : ℕ), AlgebraMapRangeCondition G g → AlgebraMapRangeCondition (shift G a b) g

def CoeffConditionEvalEvalCondition : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (X : ℝ), IrreducibleMapRingHomCondition G →
  CoeffCondition_12 G r → ArithmeticCondition_321 G r → 1 ≤ X → ((evalEvalInProof_2 G X).ncard : ℝ) ≤ C * X ^ ε

def CoeffConditionEvalEvalCondition_2 : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  IrreducibleMapRingHomCondition G → CoeffCondition_12 G r → (∃ g, 1 ≤ g ∧ AlgebraMapRangeCondition G g) → 1 ≤ N →
    ((evalEvalInProof G a b N).ncard : ℝ) ≤ C * N ^ ε

def ArithmeticCondition_281 : Prop :=
  IrreducibleCondition → IrreducibleNatDegreeCondition_3 → CorollariesCurvesCondition_27 → CorollariesCurvesCondition_32 →
    ∀ G : ℚ[X][X], IrreducibleMapRingHomCondition G → 0 < G.natDegree → ∃ g, AlgebraMapRangeCondition G g

def CorollariesCondition_48 : Prop := IrreducibleCoeffConditionCondition → MatrixCastCondition_7 → NumberFieldIsGaloisCondition_3

def CorollariesCurvesCondition_35 : Prop := Corollaries.Curves.NumberFieldFinrankCondition_63 → IrreducibleCoeffConditionCondition_2

def NatDegreeCondition : Prop := IrreducibleCondition → (∀ G : ℚ[X][X], IrreducibleMapRingHomCondition G → 0 < G.natDegree → ∃ g, AlgebraMapRangeCondition G g) →
  NumberFieldIsGaloisCondition_3 → IrreducibleCoeffConditionCondition_2 → CoeffConditionExpCondition_2 → CoeffConditionExpCondition → CoeffConditionEvalEvalCondition

def ShiftConditionCondition : Prop := IrreducibleCondition → ShiftEvalEvalCondition → CoeffConditionShiftCondition → ShiftCondition_3 → ShiftCondition_4 →
  NumberFieldIsGaloisCondition_3 → IrreducibleCoeffConditionCondition_2 → CoeffConditionExpCondition → CoeffConditionEvalEvalCondition_2

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
