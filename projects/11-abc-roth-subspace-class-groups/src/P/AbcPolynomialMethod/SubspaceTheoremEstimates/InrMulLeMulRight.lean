import P.AbcPolynomialMethod.SubspaceTheoremEstimates.MvPolynomial2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa6

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace

def explicitBounds_73 (N t : ℕ) : ℕ := 64 * N * (t + 1)
def explicitBounds_10 (N q t : ℕ) : ℕ := explicitBounds_73 N t ^ 2 * (2 * kappa6 N q) - 1
def matrixZModEqProd (N q t : ℕ) : ℕ := 48 * N * (explicitBounds_10 N q t + 1) * (t + 1)
def explicitBounds_8 (N q d t : ℕ) : ℕ := (4 * explicitBounds_10 N q t + 4) * (explicitBounds_10 N q t + 1) * (matrixZModEqProd N q t + 1) + 8 * kappa11 N
    q d t + 5
def eD (N q d t : ℕ) : ℕ := d * ((explicitBounds_10 N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)
def explicitBounds_27 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * explicitBounds_8 N q d t
def explicitBounds_11 (N q t : ℕ) : ℕ := (matrixZModEqProd N q t - explicitBounds_10 N q t) * kappa9 N q t
def explicitBounds_21 (N q t : ℕ) : ℕ := kappa9 N q t * N * matrixZModEqProd N q t
def explicitBounds_25 (N q d t : ℕ) : ℕ := explicitBounds_39 (explicitBounds_10 N q t) (explicitBounds_27 N q d t)
def explicitBounds_42 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * explicitBounds_8 N q d t * (2 * kappa11 N q d t * eD N q d t + 2 * kappa11 N q d t) + explicitBounds_8
      N q d t +
    2 * explicitBounds_25 N q d t * N)
def explicitBounds_30 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * explicitBounds_25 N q d t
  | j + 2 => explicitBounds_30 N q d t u (j + 1) + explicitBounds_25 N q d t +
      (d - 1) * (4 * (explicitBounds_30 N q d t u (j + 1) + explicitBounds_25 N q d t) + 2 + explicitBounds_42 N q d t u)
def explicitBounds_31 (N q d t u j : ℕ) : ℕ := 4 * (explicitBounds_30 N q d t u (j - 1) + explicitBounds_25 N q d t) + 2 + explicitBounds_42 N q d t u
def explicitBounds_18 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => explicitBounds_8 N q d t
  | j + 1 => explicitBounds_31 N q d t u (j + 2)
def explicitBounds_22 (N q _t : ℕ) : ℕ := q * N
def explicitBounds_41 (N q t : ℕ) : ℕ := 8 * N * matrixZModEqProd N q t * (t + 1)
def explicitBounds_29 (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * eD N q d t + 4 * kappa11 N q d t + explicitBounds_21 N q t * explicitBounds_22 N q t * (8 * d * N + 8) +
      4 * N + 4
def primeWittVector (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + explicitBounds_10 N q t + matrixZModEqProd N q t + kappa11 N q d t + explicitBounds_8 N q d t + eD N q d t + explicitBounds_21 N q t +
    explicitBounds_27 N q d t + explicitBounds_25 N q d t + explicitBounds_42 N q d t u + explicitBounds_30 N q d t u (d + 1) + explicitBounds_31 N q d t u (d + 1) +
    explicitBounds_29 N q d t + explicitBounds_22 N q t + 10) ^ 8

def inlInr_25 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : InrCarrier N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * kappa11 N q d t + 1 / (2 * eD N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * kappa11 N q d t + c ρ i + 1 / (2 * eD N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * kappa11 N q d t - (kappa9 N q t * ∑ i, c ρ i + N * kappa8 N q) + 1 / (2 * eD N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * kappa11 N q d t : ℝ), (2 * kappa11 N q d t + 1 / (2 * eD N q d t)) * eD N q d t + 2 * kappa11
        N q d t,
      explicitBounds_29 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, explicitBounds_29 N q d t, explicitBounds_29 N q d t] :
              Fin 8 → ℝ) k
  | _ => explicitBounds_29 N q d t

def explicitBounds_19 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * kappa11 N q d t * eD N q d t + kappa11 N q d t + 1) * explicitBounds_8 N q d t
  | j + 1 => d * (explicitBounds_8 N q d t * ((2 * kappa11 N q d t + 1 / (2 * eD N q d t)) * eD N q d t + 2 * kappa11 N
      q d t) +
      explicitBounds_25 N q d t * N) + (1 + 1 / (4 * d)) * h' * explicitBounds_30 N q d t u (j + 2)

theorem mulLeMulRightSubLeLe {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) : explicitBounds_11 N q t ≤ explicitBounds_21 N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
