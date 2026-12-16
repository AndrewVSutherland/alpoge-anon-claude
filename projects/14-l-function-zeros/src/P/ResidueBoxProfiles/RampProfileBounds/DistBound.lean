module
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem distBound_54 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (P : Nat.Primes) (c : ℝ≥0) (x y : (w.core P).W'.M.F) :
    dist (c • x) (c • y) ≤ c * dist x y := by
  exact (ArithmeticProofFramework.RadialMetricAction.distIdentity c x y).le

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
