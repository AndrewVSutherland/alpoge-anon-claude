module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def heightOneSpectrumValuation {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def AevalNatDegreeCondition (F : Type) [Field F] [NumberField F] (f : ℚ[X]) (ε C : ℝ) : Prop :=
  ∀ x : F, aeval x f ≠ 0 → ((f.natDegree : ℝ) - 1 - ε) * ht x ≤ heightOneSpectrumValuation f x + C

def IsAlgClosedCharZeroCondition (f : ℚ[X]) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → AevalNatDegreeCondition F f ε (err (log |(discr F : ℝ)|))

def SeparableCondition_2 : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, IsAlgClosedCharZeroCondition f d ε (fun L => A * (1 + L))

def SeparableCondition : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, IsAlgClosedCharZeroCondition f d ε (fun L => L / d + C)

def LogarithmicRadicalCondition_3 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + ε) * logarithmicRadical x + C

def SeparableCondition_3 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, AevalNatDegreeCondition F f ε C

def rangeNatDegree (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)

def CastRingHomSeparableCondition_2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * rangeNatDegree f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ)

end Corollaries
