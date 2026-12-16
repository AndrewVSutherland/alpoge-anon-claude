module

public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData)

structure NeZeroFamZModCellData (sc : UltrafilterTendstoAtTopRepData) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends FamImpl w (ZMod q) where
  cell : ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 → ∀ J : w.AtTopMeasureCondition sc Q a,
    ∀ (B : MixedSampleSpace → ZMod Q) (X : MixedSampleSpace → ZMod q), IsUniformLocal (fun o => (B o, X o)) →
      dist (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ 1 / sc.T

end ArtinLSeries
