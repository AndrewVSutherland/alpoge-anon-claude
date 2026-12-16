module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

noncomputable def upperHalfPlane (c : ℕ) : ℍ :=
  if c = 0 then UpperHalfPlane.mk (-1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I) (by simp)
  else UpperHalfPlane.I

def corollariesInProof_7 (c : ℕ) : Fin 3 := if c = 0 then 2 else 1

def VAddCondition {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ x : L, x ≠ 0 → v' ⟨ι x, hK x⟩ = (2 : ℝ≥0) ^ (-vAdd w x)

def ZModPeriodPairCondition (K : Subfield ℂ) (p c : ℕ) : Prop :=
  ∀ (γ : SL(2, ℤ)) (k : Fin 3) (a b : Fin 2 → ZMod p),
    periodPair_2 k p a (γ • upperHalfPlane c) ∈ K ∧ periodPair_9 p a b (γ • upperHalfPlane c) ∈ K

def ZModPeriodPairCondition_2 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (p : ℕ) (k : Fin 3) (τ τ₀ : ℍ) (g : SL(2, ℤ)) (K : Subfield ℂ) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ (h₁ : periodPair_2 k p a τ ∈ K) (h₂ : periodPair_2 k p a (g • τ₀) ∈ K),
    v' ⟨_, h₂⟩ ≤ 1 ∧ v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1

end Corollaries
