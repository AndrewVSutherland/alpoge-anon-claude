module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

namespace EffectiveFormImpl

def effectiveForm (m : ℕ) : ℕ := (m + 2) ^ ((m + 2) ^ (m + 2))

theorem mBound_8 (m : ℕ) : m ≤ effectiveForm m :=
  calc m ≤ m + 2 := by omega
    _ ≤ (m + 2) ^ ((m + 2) ^ (m + 2)) := Nat.le_self_pow (pow_pos (by omega) _).ne' _

def effectiveForm_4 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (G (effectiveForm m)))

def effectiveForm_3 (G : ℕ → ℕ) (m : ℕ) : ℕ := 8 * (m + 1) ^ 3 * (effectiveForm_4 G m + 1)

def effectiveForm_8 (G : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (m d : ℕ) : ℕ :=
  4 * (m + 1) ^ 3 * (effectiveForm_4 G m + 1) * (C (effectiveForm_3 G m) d + (effectiveForm_4 G m + m + 2) ^ 2 * (d + 1))

def arithmeticAbelianHeights_6 (g : ℕ) : ℕ := (g + 2) ^ 2

def maxInProof_38 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (effectiveForm_3 G m) + G (max (effectiveForm m) (G (effectiveForm m)))

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
