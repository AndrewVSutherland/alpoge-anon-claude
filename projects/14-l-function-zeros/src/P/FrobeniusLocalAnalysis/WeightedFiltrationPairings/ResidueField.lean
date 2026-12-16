module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MLeNNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData)

def spanUniv_13 : E.w.W.M.F := boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k)

def supportEqAlgebraMap (j : Fin F.M) : MixedSampleSpace → expIdentity E.w.D F.q := E.coeffIdentity F.X (F.elimInProof_4 j)

def spanUniv_25 (X₀ : MixedSampleSpace → expIdentity E.w.D F.q) : E.w.W.M.F := E.ℛ.fractionRingAlgebraMap F.y F.q X₀ ⊞₂ F.spanUniv_3

def residueFieldInProof (X₀ : MixedSampleSpace → expIdentity E.w.D F.q) : E.w.W.M.F :=
  (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q X₀ ⊞₂ spanUniv_13 F) ⊞₂ E.ℛ.fractionRingAlgebraMap F.c F.q X₀



end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

end
