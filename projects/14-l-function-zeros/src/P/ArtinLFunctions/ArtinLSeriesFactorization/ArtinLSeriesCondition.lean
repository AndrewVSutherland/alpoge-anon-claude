module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr
public import P.ArtinLFunctions.BrauerInduction.ArtinLSeriesCondition
public import P.ArtinLFunctions.ArtinHolomorphy.Coeff
public import P.ArtinLFunctions.ArtinHolomorphy.NumberFieldIsGaloisCondition
public import P.ArtinLFunctions.ExplicitFormula.Matrix
public import P.ClassFieldTheory.RiemannHypothesisReductions.HasZeroFreeRegularizedZetaContinuation

@[expose] public section

namespace ArtinLSeries

open NumberField IsDedekindDomain

noncomputable section

open scoped Classical in
def artinLSeries_14 {H : Type*} [Group H] (ψ : H →* ℂˣ) : ℕ :=
  if ψ = 1 then 1 else 0

def ArtinLSeriesCondition_12 {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∀ θ : G → ℂ, StarRingEndCondition θ → 0 ≤ (∑ g, θ g * χ g).re

end

end ArtinLSeries
