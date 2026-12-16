module
public import P.ThetaIntegralModels.ThetaConstants.MatrixOpensCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def arithmeticAbelianHeights_19 (τ : Matrix (Fin g) (Fin g) ℂ) : arithmeticAbelianHeights g → ℂ :=
  fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.1 / 2 else τ p.1.1 p.1.2

theorem matrixIdentity_205 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    matrixInProof_117 (arithmeticAbelianHeights_19 τ) = τ := by
  ext i j
  rw [matrixEqAdd_10]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [arithmeticAbelianHeights_19, h.le, not_le.2 h, h.ne]
  · simp only [arithmeticAbelianHeights_19, le_refl, dite_true, ite_true]
    ring
  · simp [arithmeticAbelianHeights_19, h.le, not_le.2 h, h.ne, hτ.apply i j]

def elimFactor (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (x : arithmeticAbelianHeights_4 g → ℂ) : arithmeticAbelianHeights_4 g → ℂ :=
  fun o => o.elim (x none * factor (matrixInProof_68 x)) fun p => arithmeticAbelianHeights_19 (act (matrixInProof_68 x)) p

theorem matrixEqAct {act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hact : ∀ τ, τ.IsSymm → (act τ).IsSymm) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    matrixInProof_68 (elimFactor act factor x) = act (matrixInProof_68 x) := by
  exact matrixIdentity_205 (hact _ (matrixIsSymm_4 _))

theorem elimFactorEqFactor (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
    (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    elimFactor act factor x none = x none * factor (matrixInProof_68 x) := rfl

def matrixInProof_116 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def arithmeticAbelianHeights_94 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) : Fin (g + 1) → ℂ :=
  fun i => if i = 0 then z 0 / τ 0 0 else z i - z 0 * τ 0 i / τ 0 0

def arithmeticAbelianHeights_34 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : ℂ := (-I * τ 0 0) ^ (-(1 / 2 : ℂ))

end Arithmetic.AbelianHeights
