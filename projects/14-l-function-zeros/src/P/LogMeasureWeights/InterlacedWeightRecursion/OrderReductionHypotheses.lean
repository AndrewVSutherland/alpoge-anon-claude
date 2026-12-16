module
public import Mathlib
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.Max

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.SpaceIsCompactCondition

open scoped BigOperators

variable (e al primrecGtUnpair_2 : ℝ) (ω : ℕ → ℝ) (n : ℕ)

def polynomialMvPolynomial : ℝ := 1 / 2 + e

def gam : ℝ := 2 * al - 1 - 2 * primrecGtUnpair_2

def minInProof_5 : ℝ := min (1 / 2) (1 - al + primrecGtUnpair_2)

def T : ℕ → ℝ
  | 0 => min (minInProof_5 al primrecGtUnpair_2) (ω 0 + 1 - polynomialMvPolynomial e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - polynomialMvPolynomial e)) (T i + ω i + ω (i + 1) - 2 * e))

def zilberPinkHeightsIdentity (i : ℕ) : ℝ := if al - primrecGtUnpair_2 < T e al primrecGtUnpair_2 ω i then T e al primrecGtUnpair_2 ω i else min (T e al primrecGtUnpair_2 ω i) primrecGtUnpair_2

def rankLeMinpoly (i : ℕ) : ℝ := T e al primrecGtUnpair_2 ω i - zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i

def q (i : ℕ) : ℝ := zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i + ∑ l ∈ Finset.Ioo i n, (T e al primrecGtUnpair_2 ω l + zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω l)

def p (i : ℕ) : ℝ := q e al primrecGtUnpair_2 ω n i + rankLeMinpoly e al primrecGtUnpair_2 ω i

def a' (i : ℕ) : ℝ := ω i + 1 + q e al primrecGtUnpair_2 ω n i

def c' (i : ℕ) : ℝ := ω i + p e al primrecGtUnpair_2 ω n i

def eNNRealLeBall (i : ℕ) : ℝ := (a' e al primrecGtUnpair_2 ω n (i + 1) + c' e al primrecGtUnpair_2 ω n i) / 2

def minInProof_2 : ℕ → ℝ
  | 0 => a' e al primrecGtUnpair_2 ω n 0
  | i + 1 => min (a' e al primrecGtUnpair_2 ω n (i + 1)) (eNNRealLeBall e al primrecGtUnpair_2 ω n i)

def spanUniv_5 (i : ℕ) : ℝ := max (c' e al primrecGtUnpair_2 ω n i) (eNNRealLeBall e al primrecGtUnpair_2 ω n i)

def mvPolynomialBound_3 (i : ℕ) : ℝ := MaxLeMaxAntitoneTheory.toNNRealInProof_2 (gam al primrecGtUnpair_2) e ω i

def toNNRealInProof_4 (i : ℕ) : ℝ := MaxLeMaxAntitoneTheory.toNNRealInProof_3 e ω i

def minInProof (i : ℕ) : ℝ := p e al primrecGtUnpair_2 ω n i + mvPolynomialBound_3 e al primrecGtUnpair_2 ω i + zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i

def toNNRealInProof_9 (i : ℕ) : ℝ := q e al primrecGtUnpair_2 ω n i + toNNRealInProof_4 e ω i - zilberPinkHeightsIdentity e al primrecGtUnpair_2 ω i

def d (i : ℕ) : ℝ := minInProof e al primrecGtUnpair_2 ω n i - toNNRealInProof_9 e al primrecGtUnpair_2 ω n i

structure OrderReductionHypotheses (i₀ : ℕ) : Prop where
  valuePos : 0 < e
  addLeLog : e ≤ 1 / 4
  hAlNonneg : 0 ≤ al
  coeffGtLePow : al ≤ 1
  hValuePos_14 : 0 < primrecGtUnpair_2
  hValueNonneg_9 : ∀ i, 0 ≤ ω i
  subringIdentityIdentity_3 : Antitone ω
  matrixEqZero_23 : ∀ i, i₀ ≤ i → ω i = 0
  hMaxBound : ∀ i, ω i ≤ ω (i + 1) + max (gam al primrecGtUnpair_2) 0
  hNBound : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n


end ZeroFreeHalfPlane.SpaceIsCompactCondition
