module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.PrimeLog
public import P.ArtinLFunctions.ExplicitFormula.Matrix
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

namespace ArtinLSeries

open Complex

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def maxMin_10 (ξ h x : ℝ) : ℝ :=
  max 0 (min 1 ((ξ + h - x) / h))

noncomputable def artinLSeries_17 (ξ h : ℝ) (s : ℂ) : ℂ :=
  (((ξ + h : ℝ) : ℂ) ^ (s + 1) - ((ξ : ℝ) : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

noncomputable def MatrixInProof_3.cardCoef (D : MatrixInProof_3 sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s) *
    artinLSeries_17 ξ h s

end ArtinLSeries
