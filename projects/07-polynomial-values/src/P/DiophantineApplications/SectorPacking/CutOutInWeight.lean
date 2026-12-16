import P.DiophantineApplications.SectorPacking.SectorPacking2

noncomputable section
namespace Arithmetic.Deduction.AnySector
open MvPolynomial Arithmetic.Deduction.BinaryValues Arithmetic.Deduction.SectorPacking
open scoped Polynomial

def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def DegreeTwo : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

structure cardCharZero where
  (a b c d : ℤ)
  α : ℝ
  det : a * d - b * c = 1 ∨ a * d - b * c = -1
  pos : 0 < α

def cardCharZero.set (p : cardCharZero) : Set (ℚ × ℚ) := {z | (p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2) ∈ arithmeticDeduction p.α}

def PrimesResLargeErrData (S : Set (ℚ × ℚ)) : Prop := ∃ P : List cardCharZero, P ≠ [] ∧ ∀ z, z ∈ S ↔ ∃ p ∈ P, z ∈ p.set

def BijOnRangeCondition (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop :=
  Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S} (Set.range (Nat.cast : ℕ → ℚ))

def CutOutInWeightImpl : Prop := ∀ s t : ℝ, s < t → PrimesResLargeErrData {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}

def BinaryPolynomialTotalDegreeCondition_14 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), PrimesResLargeErrData S → BijOnRangeCondition f S → 3 ≤ f.totalDegree → IsHomogeneousEvalCondition_2 f S

def MatrixConditionCondition_26 : Prop :=
  BinaryPolynomialCondition → MatrixCondition_5 → BinaryPolynomialTotalDegreeCondition_5 → SubmoduleMatrixCondition_3 → BinaryPolynomialInjOnCondition → BinaryPolynomialLandauFewCondition_2 → BinaryPolynomialLandauFewCondition → BinaryPolynomialTotalDegreeCondition_14

def BinaryPolynomialEvalCondition : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), PrimesResLargeErrData S → BijOnRangeCondition f S → IsHomogeneousEvalCondition_2 f S →
  ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
    val f z = n ∧ (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def ArithmeticDeductionCondition_9 : Prop := BinaryPolynomialAevalCondition → BinaryPolynomialEvalCondition

def BinaryPolynomialTotalDegreeCondition_15 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), PrimesResLargeErrData S → BijOnRangeCondition f S → f.totalDegree = 2

def EvalConditionCondition_4 : Prop := EvalCondition_3 → BinaryPolynomialTotalDegreeCondition_14 → BinaryPolynomialEvalCondition → BinaryPolynomialTotalDegreeCondition_15

def CutOutInWeightDegreeTwoCondition : Prop := CutOutInWeightImpl → BinaryPolynomialTotalDegreeCondition_15 → DegreeTwo

end Arithmetic.Deduction.AnySector
