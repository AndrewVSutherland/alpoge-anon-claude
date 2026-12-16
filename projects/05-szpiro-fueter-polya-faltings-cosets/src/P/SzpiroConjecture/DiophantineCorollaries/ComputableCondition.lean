module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries

open Height Module

def NumberFieldFinrankCondition_99 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ d J : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def corollariesInProof_41 (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

def CorollariesCondition_216 : Prop := NumberFieldFinrankCondition_99 corollariesInProof_41

def ComputableCondition_121 : Prop := Computable₂ corollariesInProof_41

end Corollaries
