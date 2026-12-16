module
public import P.DiophantineApplications.AbcStatementSettings.Choice
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum

@[expose] public section

namespace Corollaries

open AbcStatement Arithmetic.NumberFieldProjectivizationCondition IsDedekindDomain NumberField Real Module Height

def MvPolynomialIsWeightedHomogeneous_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          C * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + δ)

def MvPolynomialIsHomogeneousCondition_7 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + δ)

def CorollariesCondition_369 : Prop := MvPolynomialNumberFieldCondition_2 → MvPolynomialIsWeightedHomogeneous_5 ∧ MvPolynomialIsHomogeneousCondition_7

def ArithmeticCondition_36 {K : Type} [CommRing K] (a x y : K) (t : Fin 4 → K) : Prop :=
  t 0 + t 1 + t 2 + t 3 = 0 ∧
  t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3 = -6 * x ∧
  t 0 * t 1 * t 2 + t 0 * t 1 * t 3 + t 0 * t 2 * t 3 + t 1 * t 2 * t 3 = 8 * y ∧
  t 0 * t 1 * t 2 * t 3 = -(4 * a + 3 * x ^ 2)

def arithmeticInProof_92 {K : Type} [CommRing K] (t : Fin 4 → K) (σ : Equiv.Perm (Fin 4)) : K :=
  (t (σ 0) - t (σ 1)) * (t (σ 1) - t (σ 2)) * (t (σ 2) - t (σ 3))

def arithmeticInProof_84 {K : Type} [CommRing K] (t : Fin 4 → K) : Fin 5 → Fin 2 → K :=
  ![![t 0, 1], ![t 1, 1], ![t 2, 1], ![t 3, 1], ![1, 0]]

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

def NumberFieldFinrankCondition_181 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (naturalRadical m) + C

def NumberFieldFinrankCondition_96 : Prop :=
  ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (t : Fin 4 → F), finrank ℚ F ≤ 24 ∧
      ArithmeticCondition_36 (a : F) x y t ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → (p : ℤ) ∣ 2 * (4 * a ^ 3 + 27 * b ^ 2)

def ArithmeticCondition_595 : Prop := ArithmeticConditionCondition_6 → NumberFieldFinrankCondition_96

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

def NumberFieldLogCondition_21 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (arithmeticInProof_92 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def MaxConditionCondition_10 : Prop := MaxCondition_38 → NumberFieldHeightOneSpectrum_47 → ArithmeticConditionCondition_6 → NumberFieldLogCondition_21

def ArithmeticCondition_509 : Prop :=
  MvPolynomialIsHomogeneousCondition_55 → MvPolynomialIsHomogeneousCondition_34 → NumberFieldFinrankCondition_96 → NumberFieldFinrankCondition_181 → NumberFieldInjectiveCondition_6 → NumberFieldLogCondition_21 →
    MvPolynomialIsWeightedHomogeneous_5

def ArithmeticCondition_447 : Prop := MvPolynomialIsWeightedHomogeneous_5 → MvPolynomialIsHomogeneousCondition_7

end Corollaries
