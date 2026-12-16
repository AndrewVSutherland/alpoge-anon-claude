module
public import P.SerreUniformityBounds.ModularFormValueBounds.MaxConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.BelowCondition

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module

def CharZeroCorollariesCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b x y : K) (t : Fin 4 → K), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → Corollaries.ArithmeticCondition_36 a x y t → Function.Injective t

def CorollariesCondition_673 : Prop := Corollaries.ArithmeticConditionCondition_6 → CharZeroCorollariesCondition_4

def NumberFieldInjectiveCondition_26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : Fin 4 → F), Function.Injective t →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), j ≠ k →
      ∀ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1), (t 0 - t 3) * (t 1 - t 2)],
        (∑ i, min (Corollaries.vAdd v (t (i + 1) - t (i + 2))) (Corollaries.vAdd v (t (i + 3) - t (i + 2))) ≤
          Corollaries.vAdd v q + 2 * Corollaries.vAdd v (t j - t k)) ∧
        ∑ i, min (Corollaries.vAdd v (t (i + 1) - t (i + 2))) (Corollaries.vAdd v (t (i + 3) - t (i + 2))) ≤
          2 * Corollaries.vAdd v q

def NumberFieldCorollariesCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : F) (t : Fin 4 → F), y ^ 2 = x ^ 3 + a * x + b →
    Corollaries.ArithmeticCondition_36 a x y t → Function.Injective t → ∀ v : HeightOneSpectrum (𝓞 F),
      (a ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        2 * Corollaries.vAdd v q ≤ Corollaries.vAdd v (48 * a)) ∧
      (b ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        3 * Corollaries.vAdd v q ≤ Corollaries.vAdd v (1728 * b)) ∧
      (x ≠ 0 → ∃ j k : Fin 4, j ≠ k ∧ 2 * Corollaries.vAdd v (t j - t k) ≤ Corollaries.vAdd v (48 * x))

def CorollariesCondition_612 : Prop := Corollaries.ArithmeticConditionCondition_6 → NumberFieldCorollariesCondition

def NumberFieldHeightOneSpectrum_74 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), ∃ p : ℕ, p.Prime ∧
    0 < Corollaries.vAdd v (p : F) ∧
      ∀ z : ℤ, z ≠ 0 → Corollaries.vAdd v (z : F) = padicValInt p z * Corollaries.vAdd v (p : F)

def CorollariesCondition_643 : Prop :=
  CharZeroCorollariesCondition_4 → NumberFieldInjectiveCondition_26 → NumberFieldCorollariesCondition → NumberFieldHeightOneSpectrum_74 → Corollaries.NumberFieldPrimeConditionCondition

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.BelowCondition
