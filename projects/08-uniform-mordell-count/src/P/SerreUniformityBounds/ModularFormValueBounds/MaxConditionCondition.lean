module
public import P.SzpiroConjecture.MinimalDiscriminants.ArithmeticCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def SharpInequalityAtPrimeCondition : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt n ε C) → ∀ (a b X Y : ℤ) (d : ℕ),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → IsScalingMinimal a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 →
      log (max |(X : ℝ)| ((d : ℝ) ^ 2)) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        4 * (1 + ε) * (log (natAbsPrimeFactors a (4 * a ^ 3 + 27 * b ^ 2)) + log (naturalRadical d) + 100) + 4 * C

def SharpInequalityAtLogCondition_2 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → log (max |(x : ℝ)| 1) ≤
      (23 / 6 + 4 * ε) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) + 420 * (1 + ε) + 4 * C

def corollariesInProof_514 {K : Type} [Field K] (t : Fin 4 → K) (i : Fin 4) : K :=
  (t (i + 1) - t (i + 2)) / (t (i + 3) - t (i + 2))

def MaxCondition_42 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 a x y t →
    max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) * max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤
      128 * ∏ i, max ‖t (i + 1) - t (i + 2)‖ ‖t (i + 3) - t (i + 2)‖

def NumberFieldPrimeConditionCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b X Y : ℤ) (d : ℕ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → IsScalingMinimal a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 → ArithmeticCondition_36 ((a * d ^ 4 : ℤ) : F) X Y t →
    ∀ v : HeightOneSpectrum (𝓞 F),
      ∑ i, min (vAdd v (t (i + 1) - t (i + 2))) (vAdd v (t (i + 3) - t (i + 2))) ≤
        2 * vAdd v (d : F) + 4 * vAdd v ((naturalRadical (Int.gcd a b) : ℕ) : F) + 12 * vAdd v (6 : F)

def MaxConditionNumberFieldCondition : Prop :=
  ArithmeticConditionCondition_6 → NumberFieldFinrankCondition_96 → MaxCondition_42 → NumberFieldPrimeConditionCondition →
    (∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
        log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (naturalRadical m) + 80)) → SharpInequalityAtPrimeCondition

def CorollariesCondition_668 : Prop := SharpInequalityAtPrimeCondition → SharpInequalityAtLogCondition_2

def SharpInequalityAtLogCondition : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b →
      log (max |(x : ℝ)| 1) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        3 * (1 + ε) * (log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + 150) + 4 * C

def NumberFieldFinrankCondition_355 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (naturalRadical m) + 80)

open scoped Classical in
def NumberFieldHeightOneSpectrum_98 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → ArithmeticCondition_36 (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
    (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 → ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 → vAdd v (p : F) = 2 ∧
      (Finset.univ.filter fun i : Fin 4 => v.valuation F (corollariesInProof_514 t i) ≠ 1 ∨
        v.valuation F (corollariesInProof_514 t i - 1) ≠ 1).card = 2 ∧
      ∀ i, min (vAdd v (t (i + 1) - t (i + 2))) (vAdd v (t (i + 3) - t (i + 2))) = 0

def MaxConditionCondition_12 : Prop :=
  ArithmeticConditionCondition_6 → NumberFieldFinrankCondition_96 → MaxCondition_42 → NumberFieldFinrankCondition_355 → NumberFieldHeightOneSpectrum_98 →
    SharpInequalityAtLogCondition

end Corollaries
