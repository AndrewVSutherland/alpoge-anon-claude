module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : LocalResolutionData L)

def icoInProof (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) : E.w.W.M.F :=
  boxSum (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) X)

def TopCondition (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 ≤ q ∧ E.P ^ r * E.Υ ^ 4 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

open Classical in
def artinLSeriesLocalResolutionData (τ : L ≃ₐ[ℚ] L) (i f : ℕ) : MvPolynomialSubringCondition L := fun τ' j => if τ' = τ ∧ j = i then f else 0

open Classical in
def toNNRealInProof_13 (σ : ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : PrimesResLargeErrData L :=
  fun τ j k => if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0

open Classical in
def logToNNReal (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) : PrimesResLargeErrData L :=
  fun τ j k => if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0

end ArtinLSeries.LocalResolutionData

end
