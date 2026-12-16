module
public import P.DiophantineApplications.CrossRatioHeights.Range

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height

def MaxCondition_39 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 a x y t →
    ∃ σ, 1 / 2 * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖arithmeticInProof_92 t σ‖

def MaxConditionCondition_14 : Prop := ArithmeticConditionCondition_6 → MaxCondition_39

def NumberFieldLogCondition_28 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (arithmeticInProof_92 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def MaxConditionCondition_13 : Prop := MaxCondition_39 → NumberFieldHeightOneSpectrum_47 → ArithmeticConditionCondition_6 → NumberFieldLogCondition_28 9

def NumberFieldInjectiveCondition_12 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 (a : F) x y t →
      Function.Injective t ∧
      heightOneSpectrumValuation_5 (arithmeticInProof_84 t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      logHeightInProof_3 (arithmeticInProof_84 t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def ArithmeticExplicitInequalities_23 : Prop := ArithmeticConditionCondition_6 → NumberFieldInjectiveCondition_12 50400

def NumberFieldFinrankCondition_273 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (naturalRadical m) + ((d ^ 3 + d ^ 2 : ℕ) : ℝ)

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl
