import P.ThetaNullHeights.SiegelMatrices.Positivity
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.MvPolynomialTotalDegreeCondition_20
open MvPolynomial Complex
open scoped Nat

variable {g : ℕ}

def cexpInProof_8 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  F (fun j => v j + M * k.1 j) (fun j => v' j + M * k.2 j) * cexpInProof τ 0 (fun j => v j + M * k.1 j) *
    cexpInProof τ 0 (fun j => v' j + M * k.2 j)

def cexpInProof_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ) : ℂ :=
  ∑' k, cexpInProof_8 M τ F v v' k

def evalInProof_13 (P : MvPolynomial (Fin g) ℂ) (u u' : Fin g → ℝ) : ℂ :=
  eval (fun j => (u j : ℂ) + I * u' j) P

def MatrixMvPolynomialCondition_30 : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ), 0 < M →
  SiegelImpl τ → (∀ c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M, evalCexp τ c P = 0) → ∀ a a' : Fin g → Fin M,
    cexpInProof_3 M τ (evalInProof_13 P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) = 0

def arithmeticExplicitInequalities (d n : ℕ) : ℕ := (n + 1) ^ ((n + 1) * d)

def MvPolynomialTotalDegreeCondition_43 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (Q : MvPolynomial ι ℂ) (ε : ℝ),
  Q.totalDegree ≤ n → (∀ j : ι → Fin (n + 1), ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ ≤ ε) →
    ∀ x : ι → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ≤ ε * arithmeticExplicitInequalities (Fintype.card ι) n * (1 + ∑ i, |x i|) ^ (Fintype.card ι * n)

def arithmeticAbelianHeights_15 (g d : ℕ) : ℕ := 2 ^ (4 * (g + d + 4)) * (g + 1)!

def MatrixSummableCondition : Prop := ∀ (g d M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (B : ℝ)
  (v v' : Fin g → ℝ), ExplicitAbelianVarieties.MatrixIsSymmHermiteHermiteData τ → arithmeticAbelianHeights_15 g d ≤ M → (∀ j, |v j| ≤ 1) → (∀ j, |v' j| ≤ 1) →
    (∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) →
      Summable (cexpInProof_8 M τ F v v') ∧
        ‖∑' k, if k = 0 then 0 else cexpInProof_8 M τ F v v' k‖ ≤ B * Real.exp (-M) * ‖cexpInProof τ 0 v * cexpInProof τ 0 v'‖

end Arithmetic.AbelianHeights.ThetaNullHeight.MvPolynomialTotalDegreeCondition_20
