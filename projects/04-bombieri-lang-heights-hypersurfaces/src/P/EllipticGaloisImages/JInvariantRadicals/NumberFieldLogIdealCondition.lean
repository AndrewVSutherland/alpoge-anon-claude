module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def logIdeal_6 {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def heightOneSpectrum_14 {F : Type} [Field F] [NumberField F] (n : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (vAdd v j = 1 ∨ vAdd v j = 2 ∨ vAdd v (j - 1728) = 1)}

def heightOneSpectrum_12 {F : Type} [Field F] [NumberField F] (n M : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -vAdd v j ∧ -vAdd v j < M}

def NumberFieldLogarithmicRadical : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (j : F) (n M : ℕ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 →
    0 < M → logarithmicRadical (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + logIdeal_6 (heightOneSpectrum_14 n j) +
      logIdeal_6 (heightOneSpectrum_12 n M j) + 2 * log 1728

def NumberFieldLogIdealCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), LogarithmicRadicalCondition F κ c → 0 ≤ κ →
    ∀ (j : F) (n M : ℕ) (ε : ℝ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 → 0 < M →
    logIdeal_6 (heightOneSpectrum_14 n j) + logIdeal_6 (heightOneSpectrum_12 n M j) ≤ ε * (ht j + 1) →
    κ * (5 / 6 + 1 / M + ε) < 1 →
    ht j ≤ (κ * (log n + ε + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + ε))

end Corollaries
