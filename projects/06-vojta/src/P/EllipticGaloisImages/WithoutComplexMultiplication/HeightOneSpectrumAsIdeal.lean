module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

namespace NumberFieldWeierstrassCurveCondition

open NumberField IsDedekindDomain Real Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

noncomputable def vAdd (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)

noncomputable def logIdeal_6 (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def heightOneSpectrum_14 (n : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (vAdd v j = 1 ∨ vAdd v j = 2 ∨ vAdd v (j - 1728) = 1)}

def heightOneSpectrum_12 (n M : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -vAdd v j ∧ -vAdd v j < M}

def NumberFieldFinrankCondition_22 (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * logarithmicRadical x + c

end NumberFieldWeierstrassCurveCondition
