module
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition2

@[expose] public section

noncomputable section

namespace Corollaries.SubmoduleConditionDetCondition

open NumberField IsDedekindDomain Module Polynomial AbcStatement IntermediateField

open scoped Classical in
def isAlgebraicHaveI (z : ℂ) : ℝ :=
  if h : IsAlgebraic ℚ z then
    haveI : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
    haveI : NumberField ℚ⟮z⟯ := ⟨⟩
    ht (IntermediateField.AdjoinSimple.gen ℚ z)
  else 0

def SeparableNatDegreeCondition_3 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def SeparableNatDegreeCondition_4 : Prop :=
  ∃ M : ℕ, ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def SeparableConditionCondition_6 : Prop := SeparableCondition → SeparableNatDegreeCondition_3

def SeparableConditionCondition_22 : Prop := SeparableCondition → SeparableNatDegreeCondition_4

def CorollariesCondition_495 : Prop := SeparableNatDegreeCondition_3 → SeparableNatDegreeCondition_4

def FormSizeCoeffLamData : Prop :=
  ∀ f : ℚ[X], f ≠ 0 → ∃ (c : ℤ) (s : ℚ) (g : ℤ[X]), Squarefree c ∧ s ≠ 0 ∧ g.IsPrimitive ∧
    f = Polynomial.C ((c : ℚ) * s ^ 2) * g.map (Int.castRingHom ℚ)

def SquarefreeIsPrimitiveCondition : Prop :=
  ∀ (r J : ℕ) (c : ℤ) (g : ℤ[X]), Squarefree c → g.IsPrimitive → g.natDegree ≤ r → r < J →
    (∀ i : ℕ, i < J → IsSquare (c * g.eval (i : ℤ))) → c ∣ (r.factorial : ℤ)

def IsSquarePrimeConditionCondition : Prop :=
  ∀ c m : ℤ, m ≠ 0 → IsSquare (c * m) → PrimeCondition_19 c m

def NatDegreeCastRingHomCondition_4 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable → g.discr ≠ 0

def NatDegreeLogCondition : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log 2 +
      (2 * (g.natDegree : ℝ) - 2) * Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure

def IsPrimitiveLogCondition : Prop :=
  ∀ g : ℤ[X], g.IsPrimitive → g ≠ 0 →
    Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((g.natDegree : ℝ) + 1) *
      ((g.map (Int.castRingHom ℂ)).roots.map
        fun z => ((minpoly ℚ z).natDegree : ℝ) * isAlgebraicHaveI z).sum

def NumberFieldHeightOneSpectrum_62 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (i D : ℤ)
      (v : HeightOneSpectrum (𝓞 F)), aeval x g = 0 → g.leadingCoeff * g.discr ∣ D →
    g.eval i ≠ 0 → PrimeCondition_19 D (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (D : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def NumberFieldLeadingCoeffCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (J : ℕ) (D : ℤ), D ≠ 0 →
    g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ PrimeCondition_19 D (g.eval (i : ℤ))) →
      heightOneSpectrumValuation (rangeInProof_14 J) x ≤
        Real.log |(D : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def CorollariesCondition_358 : Prop :=
  NumberFieldCondition_32 → NumberFieldSumCondition_2 → NumberFieldHeightOneSpectrum_62 → NumberFieldLeadingCoeffCondition

def NumberFieldFinrankCondition_348 : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (g : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ PrimeCondition_19 D (g.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def SeparableConditionCondition_16 : Prop :=
  SeparableCondition → RangeSeparableCondition → NumberFieldLeadingCoeffCondition → NumberFieldLogCondition_10 → NumberFieldLogCondition_22 →
    NumberFieldFinrankCondition_348

def CoprimeCondition_4 : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, r < J ∧ ∃ B : ℝ, ∀ (g : ℤ[X]) (c : ℤ), g.IsPrimitive → g.natDegree ≤ r →
    g.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ PrimeCondition_19 c (g.eval (i : ℤ))) →
      (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B

def CoprimeConditionCondition : Prop :=
  NumberFieldFinrankCondition_348 → IsPrimitiveLogCondition → NatDegreeLogCondition → NumberFieldIsIntegralCondition_3 → NumberFieldCondition_20 →
    CoprimeCondition_4

def CoprimeConditionCondition_4 : Prop :=
  CoprimeCondition_4 → FormSizeCoeffLamData → SquarefreeIsPrimitiveCondition → IsSquarePrimeConditionCondition →
    NatDegreeCastRingHomCondition_4 → SeparableNatDegreeCondition_3

end Corollaries.SubmoduleConditionDetCondition
