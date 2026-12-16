module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module Matrix Complex

variable {g : ℕ}

def SiegelImpl (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := τ.IsSymm ∧ (τ.map Complex.im).PosDef

abbrev CharZeroDerivationRankGermData (g M : ℕ) := (Fin g → Fin M) × (Fin g → Fin M)

def expInProof_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) :
    ℂ :=
  ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
      2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

def expInProof (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) : ℂ :=
  expInProof_2 M τ 0 c

abbrev arithmeticAbelianHeights (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

def matrixInProof_67 (p : arithmeticAbelianHeights g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

def derivExp (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M)
    (p : arithmeticAbelianHeights g) : ℂ :=
  deriv (fun t : ℂ => expInProof M (τ + t • matrixInProof_67 p) c) 0 / (2 * Real.pi * I)

abbrev Frame (g M : ℕ) := Option (arithmeticAbelianHeights g) → CharZeroDerivationRankGermData g M

def genFinsuppMembership (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  (Matrix.of fun s t : Option (arithmeticAbelianHeights g) =>
    t.elim (expInProof M τ (f s)) fun p => derivExp M τ (f s) p).det

def arithmeticAbelianHeights_2 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1 + 2 * (g + 1)

def ArithmeticAbelianHeightsCondition {ι L : Type} [Field L] (i : L →+* ℂ) (f : ι → ℂ) (y : ι → L) : Prop :=
  ∃ κ : ℂ, f = κ • (i ∘ y)

def logHeightFinrank_3 (L : Type) {L' ι : Type} [Field L] [Field L'] [NumberField L'] [Algebra L L']
    [Finite ι]
    (w : ι → L') : ℝ :=
  logHeight w / finrank L L'

end Arithmetic.AbelianHeights
