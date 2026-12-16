module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.CardZModCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.Tangent

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : LocalResolutionData L)

def artinLSeriesLocalResolutionData_10 (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ := V.2 / E.m₁ + 1

def iteratedPreimageCoord (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : (L ≃ₐ[ℚ] L) × ℕ := (E.frameInProof ^ k * V.1, V.2 - k * E.m₁)

def artinLSeriesLocalResolutionData_9 (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ :=
  if k < E.artinLSeriesLocalResolutionData_10 V then f (E.iteratedPreimageCoord V k).1 (E.iteratedPreimageCoord V k).2 else 0

open Classical in
def expInProof_68 (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℝ :=
  if ∀ k' < k, E.artinLSeriesLocalResolutionData_9 f V k' = 0 then E.expInProof_12 (E.iteratedPreimageCoord V k).2 / E.P else E.expInProof_12 (E.iteratedPreimageCoord V k).2

def localStarCondition (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ → ℝ :=
  LocalImpl.StarCondition.matrixGt_2 (E.artinLSeriesLocalResolutionData_10 V) (E.artinLSeriesLocalResolutionData_9 f V) (E.expInProof_68 f V)

def localStarCondition_2 (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ → ℝ :=
  LocalImpl.StarCondition.maxDrop (E.artinLSeriesLocalResolutionData_10 V) (E.artinLSeriesLocalResolutionData_9 f V) (E.expInProof_68 f V) (E.g.β / E.sc.T) k

def artinLSeriesLocalResolutionData_3 {ι : Type} [Fintype ι] (f : ι → MvPolynomialSubringCondition L) : MvPolynomialSubringCondition L := fun τ j => ∑ a, f a τ j

structure NLeMDepthLeDisjointNLeMData {ι : Type} [Fintype ι] (f : ι → MvPolynomialSubringCondition L) (n m F : ℕ) (Λ : ℝ) : Prop where
  nBound : 1 ≤ n
  n_le_m : n ≤ m
  hFLeM : F ≤ m
  realInProof_10 : (m : ℝ) ≤ E.Z
  natAbsLeSubgroup : m ≤ E.sc.n
  depth_le : ∀ a τ j, f a τ j ≤ n
  hAddStrictBound : ∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.intermediateFieldAlgebraicClosure
  disjoint : ∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0
  hXEqY : ∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.logInProof_8 x = E.logInProof_8 y → x = y
  flatLeM : ∀ V, E.univRange (artinLSeriesLocalResolutionData_3 f) V ≤ F
  sqrtLePow_6 : ∀ a τ j, f a τ j ≠ 0 → E.expInProof_12 (j + 1) ≤ Λ
  hMulBound_17 : (F : ℝ) * Λ / E.P ≤ E.A
  hValueNonneg_13 : 0 ≤ Λ

def artinLSeriesLocalResolutionData_6 (i : ℕ) : ℕ := (E.intermediateFieldAlgebraicClosure - 1 - i) / E.m₁

end ArtinLSeries.LocalResolutionData

end
