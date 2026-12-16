module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NthSquarefree
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries Polynomial

def CastRingHomSeparableCondition_91 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      (idealInProof_18 S (f.eval m).natAbs : ℝ) ≤ C * |(m : ℝ)| ^ (1 + ε)

def NaturalRadicalIdealCondition : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → naturalRadical k * idealInProof_18 S k ≤ (∏ p ∈ S with p.Prime, p) * k

def EvalNatDegreeCondition_2 : Prop :=
  ∀ f : ℤ[X], ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → |((f.eval m : ℤ) : ℝ)| ≤ C * |(m : ℝ)| ^ f.natDegree

def ArithmeticCondition_657 : Prop := NaturalRadicalIdealCondition → EvalNatDegreeCondition_2 → CastRingHomSeparableCondition_7 → CastRingHomSeparableCondition_91

end Arithmetic.IntegerAbcCorollaries
