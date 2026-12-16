module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module
open scoped Classical

def arithmeticVariants_15 (k : ℕ) (a b : ℤ) : ℕ :=
  if b = 1 then 12 else if k = 2 ∧ a = 1 then 16 else if k = 2 ∧ a = 2 then 8 else 0

noncomputable def valuationVAdd {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F)
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.valuation F (m : F) = 1 ∧ 0 ≤ vAdd v x then arithmeticVariants_15 k (vAdd v x) (vAdd v (x - 1728)) else 0

def NumberFieldHeightOneSpectrum_83 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (φ j : L) (p : ℕ) (g : HeightOneSpectrum (𝓞 L) → ℕ),
    φ ≠ 0 → 1 ≤ p → (∀ w, 3 * min 0 (vAdd w j) - 144 * vAdd w (p : L) + g w ≤ vAdd w φ) →
    (∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) →
      (∑ᶠ w, (g w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ 3 * ht j + 444 * log p

def EtaleCoordinatesPrimesCondition_7 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c₄ c₆ Δ y : L) (k : ℕ),
    1728 * Δ = c₄ ^ 3 - c₆ ^ 2 → Δ ≠ 0 → y ≠ 0 → w.valuation L 6 = 1 → 0 ≤ vAdd w (c₄ ^ 3 / Δ) →
    (k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ vAdd w Δ) → 0 ≤ vAdd w (y ^ 24 / Δ ^ (2 * k)) →
      (arithmeticVariants_15 k (vAdd w (c₄ ^ 3 / Δ)) (vAdd w (c₄ ^ 3 / Δ - 1728)) : ℤ) ≤ vAdd w (y ^ 24 / Δ ^ (2 * k))

def NumberFieldPrimeCondition_29 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime],
    IsCyclotomicExtension {p} F L → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.under (𝓞 F) = v.asIdeal → v.valuation F (p : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1

def NumberFieldHeightOneSpectrum_60 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F), w.asIdeal.under (𝓞 F) = v.asIdeal →
      vAdd w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * vAdd v x

def NumberFieldHeightOneSpectrum_100 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F) (m k : ℕ),
    (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1) →
    (∑ᶠ v, (valuationVAdd m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ w, (valuationVAdd m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L

def NumberFieldHeightOneSpectrum_89 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (m : ℕ), 1 ≤ m →
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (vAdd v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ ht x ∧
      ht (x - 1728) ≤ ht x + log 3456 ∧
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ log m

def NumberFieldWeierstrassCurveCondition_128 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ), W.Δ ≠ 0 → 3 ≤ p →
    (k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ vAdd v (jInv W) → (3 : ℤ) ∣ vAdd v W.Δ) →
    heightOneSpectrumValuation_3 (jInv W) ≤ 1 / p * ht (jInv W) + log p →
    (∑ᶠ v, (valuationVAdd (6 * p) k (jInv W) v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      3 * ht (jInv W) + 444 * log p →
      logarithmicRadical (jInv W / 1728) ≤ (23 / 24 + 1 / p) * ht (jInv W) + 50 * log p

def ArithmeticVariantsCondition_92 : Prop := NumberFieldHeightOneSpectrum_89 → NumberFieldWeierstrassCurveCondition_128

def ArithmeticVariantsCondition_82 : Prop :=
  NumberFieldHeightOneSpectrum_83 → EtaleCoordinatesPrimesCondition_7 → NumberFieldPrimeCondition_29 → NumberFieldHeightOneSpectrum_60 → NumberFieldHeightOneSpectrum_100 → NumberFieldWeierstrassCurveCondition_128 →
    CorollariesCondition_44

end Arithmetic.Variants.ModularFormHeights
