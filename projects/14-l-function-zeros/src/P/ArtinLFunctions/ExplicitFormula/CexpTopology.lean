module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight

@[expose] public section

namespace ArtinLSeries.EVariationOnBoundedVariationOnTheory

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def cexpInProof_6 (T : ℝ) (F : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (z * u)

noncomputable def rangeWittVector (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (y : ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (σ * τ) u

noncomputable def cexpInProof_7 (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (z : ℂ) : ℂ :=
  ∑ τ : G, cexpInProof_6 T (F (σ * τ)) z * cexpInProof_6 T (F τ) (-z)

end ArtinLSeries.EVariationOnBoundedVariationOnTheory
