module

public import P.ArtinLFunctions.ExplicitFormula.Matrix
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def cexpInProof_4 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)

def ContDiffHasCompactSupportCondition (T : ℝ) (F : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (F τ) ∧ BoundedVariationOn (F τ) (Set.Icc 0 T) ∧
    ∀ u, u ∉ Set.Icc 0 T → F τ u = 0

noncomputable def expInProof_33 (F : G → ℝ → ℝ) : G → ℝ → ℝ :=
  fun τ u => Real.exp (u / 2) * F τ u

noncomputable def iicExp (sh : G → ℕ → ℝ) (K0 : ℕ) (T δ : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊Real.exp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * Real.exp (-(δ * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * f (c ^ j * τ) u * Real.exp (-u)

noncomputable def target (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) (u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ T then u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) else 0

noncomputable def logInProof_27 (u0 T : ℝ) : ℝ :=
  u0 * Real.log (1 + T / u0)

namespace MatrixInProof_3

noncomputable def conjIdentity (D : MatrixInProof_3 sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) : ℂ :=
  ∑ σ : G, D.coef σ k * ∑ τ : G, cexpInProof_4 T (F (σ * τ)) t * starRingEnd ℂ (cexpInProof_4 T (H τ) t)

noncomputable def expBound (D : MatrixInProof_3 sh) (k : D.idx) (δ t : ℝ) : ℝ :=
  (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re

noncomputable def expBoundConjIdentity (D : MatrixInProof_3 sh) (T δ : ℝ) (F : G → ℝ → ℝ) : ℝ :=
  ∑ k, ∫ t : ℝ, D.expBound k δ t * (D.conjIdentity T k F F t).re

noncomputable def eNNReal_4 (D : MatrixInProof_3 sh) (T δ : ℝ) (F : G → ℝ → ℝ) : ENNReal :=
  ∑ k, ∫⁻ t : ℝ, ENNReal.ofReal (|D.expBound k δ t| * ∑ τ : G, ‖cexpInProof_4 T (F τ) t‖ ^ 2)

noncomputable def coefInProof (D : MatrixInProof_3 sh) : ℝ :=
  ∑ k, ∑ σ : G, ‖D.coef σ k‖

end MatrixInProof_3

end ArtinLSeries
