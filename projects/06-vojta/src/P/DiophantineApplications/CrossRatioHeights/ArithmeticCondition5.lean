module
public import P.DiophantineApplications.CrossRatioHeights.MaxConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height

def MvPolynomialIsHomogeneousCondition_55 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (arithmeticInProof_92 t) ≤ heightOneSpectrumValuation_5 (arithmeticInProof_84 t) + ε * logHeightInProof_3 (arithmeticInProof_84 t) +
          log |(discr F : ℝ)| + C

def ArithmeticCondition_457 : Prop := MvPolynomialNumberFieldCondition_2 → MvPolynomialIsHomogeneousCondition_55

def MvPolynomialIsHomogeneousCondition_34 : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), ArithmeticCondition_36 a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0

def NumberFieldInjectiveCondition_6 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 (a : F) x y t →
      Function.Injective t ∧
      heightOneSpectrumValuation_5 (arithmeticInProof_84 t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      logHeightInProof_3 (arithmeticInProof_84 t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def ArithmeticCondition_138 : Prop := ArithmeticConditionCondition_6 → NumberFieldInjectiveCondition_6

end Arithmetic.MvPolynomialIsHomogeneousCondition_7
