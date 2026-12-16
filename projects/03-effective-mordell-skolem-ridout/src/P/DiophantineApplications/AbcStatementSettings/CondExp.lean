module
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain Real Module

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def vAdd (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def normFinrank (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)

def maxValuation_2 (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (vAdd v x : ℝ) - b * max 0 (vAdd v (x - 1) : ℝ) - c * max 0 (-(vAdd v x) : ℝ))

def heightOneSpectrumMaxValuation (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), maxValuation_2 a b c v x * normFinrank v) / finrank ℚ F

def IntegralAtImpl (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1

def MvPolynomialSubtypeCondition (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAtImpl v (C • W) ∧ v.valuation F (C • W).Δ = 1

def WeierstrassCurveVariableChange_8 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAtImpl v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1

def condExpImpl (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if MvPolynomialSubtypeCondition v W then 0 else if WeierstrassCurveVariableChange_8 v W then 1 else 2

def heightOneSpectrumValuation_4 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if MvPolynomialSubtypeCondition v W then 0 else 1) * normFinrank v) / finrank ℚ F

def heightOneSpectrumCondExp_2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExpImpl v W : ℝ) * normFinrank v) / finrank ℚ F

def sInfWeierstrassCurve (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, IntegralAtImpl v (C • W) ∧
    vAdd v (C • W).Δ = n}

def heightOneSpectrumNormFinrank (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (sInfWeierstrassCurve v W : ℝ) * normFinrank v) / finrank ℚ F

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
