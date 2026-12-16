module
public import P.DiophantineApplications.BoundedHeightCurvePoints.UniformCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain Real Module AbcStatement Height

open scoped Classical

def NumberFieldHeightOneSpectrum_87 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    (v.valuation F x ≤ 1 ↔ 0 ≤ vAdd v x) ∧ (v.valuation F x = 1 ↔ vAdd v x = 0) ∧
      (v.valuation F x < 1 ↔ 0 < vAdd v x)

def PlaceValuationIdentityCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    vAdd v (x * y) = vAdd v x + vAdd v y

def NumberFieldHeightOneSpectrum_72 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    x ≠ y → min (vAdd v x) (vAdd v y) ≤ vAdd v (x - y) ∧
      (vAdd v x ≠ vAdd v y → vAdd v (x - y) = min (vAdd v x) (vAdd v y))

def NumberFieldHeightOneSpectrum_103 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    IntegralAtImpl v W → v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.c₆ ≤ 1 ∧ v.valuation F W.Δ ≤ 1

def NumberFieldWeierstrassCurveCondition_126 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j / 1728 = W.c₄ ^ 3 / (1728 * W.Δ) ∧ W.j / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ)

def NumberFieldHeightOneSpectrum_116 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    [W.IsElliptic], MvPolynomialSubtypeCondition v W → v.valuation F (6 : F) = 1 → W.j ≠ 0 → W.j ≠ 1728 →
      maxValuation_2 (1 / 3) (1 / 2) 0 v (W.j / 1728) = 0

def NumberFieldHeightOneSpectrum_124 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if v.valuation F (6 : F) < 1 then 1 else 0) * normFinrank v) ≤
      finrank ℚ F * log 6

def NumberFieldWeierstrassCurveCondition_119 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    {v : HeightOneSpectrum (𝓞 F) | ¬ MvPolynomialSubtypeCondition v W}.Finite

def NumberFieldWeierstrassCurveCondition_125 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j ≠ 0 → W.j ≠ 1728 → heightOneSpectrumMaxValuation (1 / 3) (1 / 2) 0 (W.j / 1728) ≤ heightOneSpectrumValuation_4 W + log 6

def NumberFieldLogCondition_34 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), ht y ≤ ht (y / 1728) + log 1728

def ArithmeticCondition_677 : Prop :=
  NumberFieldHeightOneSpectrum_87 → PlaceValuationIdentityCondition_2 → NumberFieldHeightOneSpectrum_103 → NumberFieldWeierstrassCurveCondition_126 → NumberFieldHeightOneSpectrum_116

def ArithmeticCondition_634 : Prop := NumberFieldHeightOneSpectrum_87 → NumberFieldHeightOneSpectrum_31 → NumberFieldLogHeightCondition_13 → NumberFieldHeightOneSpectrum_124

def ArithmeticCondition_651 : Prop :=
  NumberFieldHeightOneSpectrum_87 → NumberFieldHeightOneSpectrum_16 → NumberFieldWeierstrassCurveCondition_119

def ArithmeticCondition_672 : Prop :=
  NumberFieldHeightOneSpectrum_87 → NumberFieldHeightOneSpectrum_16 → NumberFieldHeightOneSpectrum_116 → NumberFieldHeightOneSpectrum_124 → NumberFieldWeierstrassCurveCondition_119 → NumberFieldWeierstrassCurveCondition_125

def ArithmeticCondition_661 : Prop := NumberFieldLogHeightCondition_13 → NumberFieldLogCondition_34

def ArithmeticCondition_666 : Prop :=
  NumberFieldWeierstrassCurveCondition_125 → NumberFieldLogCondition_34 → NumberFieldLogHeightCondition_13 → NumberFieldFinrankCondition_184 → NumberFieldFinrankCondition_219

def ArithmeticCondition_659 : Prop :=
  NumberFieldWeierstrassCurveCondition_125 → NumberFieldLogCondition_34 → NumberFieldLogHeightCondition_13 → NumberFieldFinrankCondition_180 → NumberFieldFinrankCondition_270

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
