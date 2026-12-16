module
public import P.DiophantineApplications.ConsecutiveSquareValues.IsRationalDistanceSet

@[expose] public section

noncomputable section

namespace Corollaries.HeightOneSpectrumIsDedekindDomainTheory

open NumberField IsDedekindDomain Module Polynomial AbcStatement

def heightOneSpectrumValuation_8 {F : Type} [Field F] [NumberField F] (p q : Finset F) (z w : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def AddSubgroupIntermediateField (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ p q : Finset F, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 2) F) (C : ℝ), G ≠ 0 ∧
    ∀ z w : F, z ∉ p → w ∉ q → MvPolynomial.eval ![z, w] G ≠ 0 →
      ((p.card : ℝ) - 1 - ε) * ht z + ((q.card : ℝ) - 1 - ε) * ht w ≤
        heightOneSpectrumValuation_8 p q z w + C

def NumberFieldFinrankCondition_296 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → AddSubgroupIntermediateField F

def InjectiveMvPolynomialCondition_4 : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧
    ∀ x y : ℚ, (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) →
      MvPolynomial.eval ![x, y] Q = 0

def CorollariesCondition_329 (P : Fin 4 → ℚ × ℚ) : Prop :=
  ∃ i j k : Fin 4, ((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0

def InjectiveMvPolynomialCondition_3 : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → CorollariesCondition_329 P →
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        MvPolynomial.eval ![x, y] Q = 0

def MvPolynomialEvalCondition_27 : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
    (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
        (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → MvPolynomial.eval ![x, y] Q = 0

def affineLine (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | a * p 0 + b * p 1 = c}

def EuclideanSpaceDistConditionCondition_8 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ affineLine a b c).Infinite → (S \ affineLine a b c).encard ≤ 4

def EuclideanSpaceDistConditionCondition_4 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r → (S ∩ Metric.sphere c r).Infinite →
      (S \ Metric.sphere c r).encard ≤ 4

def EuclideanSpaceDistConditionCondition_6 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ affineLine a b c).Infinite) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def EuclideanSpaceDistConditionCondition_7 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S \ affineLine a b c).encard ≤ 4) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S \ Metric.sphere c r).encard ≤ 4

def CorollariesCondition_399 : Prop := NumberFieldFinrankCondition_296 → InjectiveMvPolynomialCondition_4

def CorollariesCondition_545 : Prop := NumberFieldFinrankCondition_296 → InjectiveMvPolynomialCondition_3

def CorollariesCondition_503 : Prop := NumberFieldFinrankCondition_296 → MvPolynomialEvalCondition_27

def CorollariesCondition_494 : Prop := CastRingHomSeparableCondition_2 → EuclideanSpaceDistConditionCondition_8

def CorollariesCondition_530 : Prop := CastRingHomSeparableCondition_2 → EuclideanSpaceDistConditionCondition_4

def CorollariesCondition_532 : Prop := EuclideanSpaceDistConditionCondition_6 → CastRingHomSeparableCondition_2 → EuclideanSpaceDistConditionCondition_7

end Corollaries.HeightOneSpectrumIsDedekindDomainTheory
