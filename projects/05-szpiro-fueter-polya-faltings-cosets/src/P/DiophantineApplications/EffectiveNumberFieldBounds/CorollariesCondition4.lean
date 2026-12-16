module
public import P.DiophantineApplications.ConsecutiveSquareValues.AffineLine
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition2

@[expose] public section

noncomputable section

namespace Corollaries.HeightOneSpectrumIsDedekindDomainTheory

open NumberField IsDedekindDomain Module Polynomial AbcStatement

section Defs

variable {F : Type} [Field F] [NumberField F]

def withZeroLog (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (-WithZero.log (v.valuation F y)).toNat

def isIntegralAdjoin_3 (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (WithZero.log (v.valuation F y)).toNat

def valuationLog (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (isIntegralAdjoin_3 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def neZeroUnit (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (withZeroLog v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def ValuationCondition_33 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F) : Prop :=
  (∀ i, v.valuation F (p i) ≤ 1) ∧ (∀ i, v.valuation F (q i) ≤ 1) ∧
    (∀ i j, i ≠ j → v.valuation F (p i - p j) = 1) ∧ ∀ i j, i ≠ j → v.valuation F (q i - q j) = 1

end Defs

def corollariesInProof_33 (a b c : ℝ) : Set ℂ := {z | a * z.re + b * z.im = c}

def NumberFieldValuationLogCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F),
    valuationLog y ≤ ht y ∧ (y ≠ 0 → neZeroUnit y ≤ ht y)

def NumberFieldHeightOneSpectrum_77 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F)
      (v : HeightOneSpectrum (𝓞 F)) (z w : F),
    1 ≤ M → ValuationCondition_33 v p q → (∀ i, z ≠ p i) → (∀ i, w ≠ q i) →
      (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
      (1 < v.valuation F z ∨ 1 < v.valuation F w ∨ (∃ i, v.valuation F (z - p i) < 1) ∨
        ∃ i, v.valuation F (w - q i) < 1) →
      2 ≤ ∑ i, withZeroLog v (z - p i) + isIntegralAdjoin_3 v z + ∑ i, withZeroLog v (w - q i) + isIntegralAdjoin_3 v w

open scoped Classical in
def NumberFieldInjectiveCondition_25 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M →
    Function.Injective p → Function.Injective q → ∃ C : ℝ, ∀ z w : F,
      (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        heightOneSpectrumValuation_8 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + C

def CorollariesCondition_687 : Prop := NumberFieldValuationLogCondition → NumberFieldHeightOneSpectrum_77 → NumberFieldInjectiveCondition_25

def NumberFieldInjectiveCondition_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], AddSubgroupIntermediateField F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ (G : MvPolynomial (Fin 2) F) (B : ℝ), G ≠ 0 ∧ ∀ z : F,
      (∀ i, z ≠ p i) → (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        MvPolynomial.eval ![z, τ z] G ≠ 0 → ht z ≤ B

def CorollariesCondition_510 : Prop :=
  NumberFieldInjectiveCondition_25 → Corollaries.NumberFieldCondition_28 → Corollaries.NumberFieldLogCondition_10 → NumberFieldInjectiveCondition_28

def NumberFieldInjectiveCondition_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], AddSubgroupIntermediateField F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) → MvPolynomial.eval ![z, τ z] G = 0

def CorollariesCondition_498 : Prop := NumberFieldInjectiveCondition_28 → NumberFieldInjectiveCondition_22

def NumberFieldFinrankCondition_223 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F), finrank ℚ F = 2 ∧
    ∃ (τ : F ≃ₐ[ℚ] F) (j : F), j ^ 2 = -1 ∧ τ j = -j

def NumberFieldFinrankCondition_302 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ (τ : F ≃ₐ[ℚ] F) (j : F),
    j ^ 2 = -1 → τ j = -j → ∀ G : MvPolynomial (Fin 2) F, G ≠ 0 →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ x y : ℚ,
        MvPolynomial.eval ![(x : F) + j * y, τ ((x : F) + j * y)] G = 0 →
          MvPolynomial.eval ![x, y] Q = 0

def CorollariesCondition_497 : Prop :=
  NumberFieldFinrankCondition_223 → NumberFieldFinrankCondition_302 → NumberFieldInjectiveCondition_22 → CorollariesCondition_399

def CorollariesCondition_699 : Prop := InjectiveMvPolynomialCondition_4 → InjectiveMvPolynomialCondition_3

def CorollariesCondition_520 : Prop := InjectiveMvPolynomialCondition_3 → MvPolynomialEvalCondition_27

def CastRingHomSeparableCondition_60 : Prop :=
  ∀ f : ℚ[X], f.Separable → f.natDegree = 6 → {x : ℚ | ∃ y : ℚ, f.eval x = y ^ 2}.Finite

def CorollariesCondition_456 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_60

def CorollariesInfiniteCondition : Prop :=
  ∀ S : Set ℂ, Corollaries.CorollariesCondition_6 S → 0 ∈ S → 1 ∈ S →
    {z ∈ S | z.im = 0}.Infinite → {z ∈ S | z.im ≠ 0}.encard ≤ 4

def CorollariesCondition_496 : Prop := CastRingHomSeparableCondition_60 → CorollariesInfiniteCondition

def CorollariesInfiniteCondition_2 : Prop :=
  ∀ S : Set ℂ, Corollaries.CorollariesCondition_6 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ corollariesInProof_33 a b c).Infinite → (S \ corollariesInProof_33 a b c).encard ≤ 4

def CorollariesCondition_609 : Prop := CorollariesInfiniteCondition → CorollariesInfiniteCondition_2

def CorollariesMetricCondition : Prop :=
  ∀ S : Set ℂ, Corollaries.CorollariesCondition_6 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    (S ∩ Metric.sphere c r).Infinite → (S \ Metric.sphere c r).encard ≤ 4

def CorollariesCondition_631 : Prop := CorollariesInfiniteCondition_2 → CorollariesMetricCondition

def CorollariesCondition_677 : Prop :=
  CorollariesInfiniteCondition_2 → CorollariesMetricCondition → EuclideanSpaceDistConditionCondition_8 ∧ EuclideanSpaceDistConditionCondition_4

end Corollaries.HeightOneSpectrumIsDedekindDomainTheory
