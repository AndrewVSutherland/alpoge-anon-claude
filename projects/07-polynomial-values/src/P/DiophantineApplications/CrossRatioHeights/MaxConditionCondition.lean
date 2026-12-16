module
public import P.DiophantineApplications.CrossRatioHeights.IsWeightedHomogeneousMax

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height

def ArithmeticConditionCondition_6 : Prop :=
  ∀ (K : Type) [CommRing K] (a b x y : K) (t : Fin 4 → K), y ^ 2 = x ^ 3 + a * x + b →
    ArithmeticCondition_36 a x y t → ∀ u v : K, u = (t 0 - t 1) * (t 2 - t 3) → v = (t 0 - t 2) * (t 3 - t 1) →
      u + v = -((t 0 - t 3) * (t 1 - t 2)) ∧ u ^ 2 + u * v + v ^ 2 = -48 * a ∧
      ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 = (1728 * b) ^ 2 ∧
      (u * v * (u + v)) ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2)

def MaxCondition_38 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 a x y t →
    ∃ σ, c * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖arithmeticInProof_92 t σ‖

def MaxConditionCondition_11 : Prop := ArithmeticConditionCondition_6 → MaxCondition_38

def NumberFieldHeightOneSpectrum_47 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 (a : F) x y t → ∀ v : HeightOneSpectrum (𝓞 F), ∃ σ,
      vAdd v (arithmeticInProof_92 t σ) + vAdd v ((naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs : ℕ) : F) ≤
        vAdd v ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) + 4 * vAdd v (6 : F)

def ArithmeticCondition_588 : Prop := ArithmeticConditionCondition_6 → NumberFieldHeightOneSpectrum_47

def NumberFieldLogCondition_21 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (arithmeticInProof_92 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def MaxConditionCondition_10 : Prop := MaxCondition_38 → NumberFieldHeightOneSpectrum_47 → ArithmeticConditionCondition_6 → NumberFieldLogCondition_21

end Arithmetic.MvPolynomialIsHomogeneousCondition_7
