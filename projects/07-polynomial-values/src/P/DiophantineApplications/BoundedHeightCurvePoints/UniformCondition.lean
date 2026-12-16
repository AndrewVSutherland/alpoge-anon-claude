module
public import P.DiophantineApplications.AbcStatementSettings.NumberFieldFinrankCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain Real Module AbcStatement Height

def NumberFieldHeightOneSpectrum_49 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(vAdd v x : ℝ)) * normFinrank v

def NumberFieldHeightOneSpectrum_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(vAdd v x : ℝ)) * normFinrank v) ≤ logHeight₁ x

def NumberFieldHeightOneSpectrum_52 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    vAdd v x⁻¹ = -vAdd v x

def NumberFieldHeightOneSpectrum_31 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (vAdd v x : ℝ) * normFinrank v) ≤ logHeight₁ x

def NumberFieldLogHeightCondition_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n

def NumberFieldLogHeightCondition_23 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2

def NumberFieldHeightOneSpectrum_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | vAdd v x ≠ 0}.Finite

def NumberFieldLogarithmicRadical_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      logarithmicRadical x ≤ heightOneSpectrumMaxValuation a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (vAdd v x : ℝ) * normFinrank v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (vAdd v (x - 1) : ℝ) * normFinrank v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(vAdd v x : ℝ)) * normFinrank v)) / finrank ℚ F

def ArithmeticCondition_682 : Prop :=
  NumberFieldHeightOneSpectrum_28 → NumberFieldHeightOneSpectrum_31 → NumberFieldLogHeightCondition_23 → NumberFieldLogarithmicRadical_4 → SharpInequalityAtCondition → NumberFieldFinrankCondition_184

def UniformCondition_20 : Prop :=
  NumberFieldHeightOneSpectrum_28 → NumberFieldHeightOneSpectrum_31 → NumberFieldLogHeightCondition_23 → NumberFieldLogarithmicRadical_4 → UniformImpl → NumberFieldFinrankCondition_180

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
