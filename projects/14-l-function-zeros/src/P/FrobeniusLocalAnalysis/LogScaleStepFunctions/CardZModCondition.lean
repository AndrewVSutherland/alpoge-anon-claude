module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinLSeries

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalResolutionData

variable (E : LocalResolutionData L)

def CardZModCondition (f : MvPolynomialSubringCondition L) : ℝ :=
  ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
    ∑ k ∈ (Finset.Icc 1 E.intermediateFieldAlgebraicClosure).filter (fun k => j + k * E.m₁ < E.intermediateFieldAlgebraicClosure),
      E.localResolutionData_2 * E.expInProof_12 j * (f (E.frameInProof ^ k * τ) j : ℝ) * f τ (j + k * E.m₁)

end LocalResolutionData

end ArtinLSeries
