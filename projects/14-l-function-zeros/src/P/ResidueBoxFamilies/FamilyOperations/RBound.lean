module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.DiteEqRightIffIsRatTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem rBound_17 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {y : w.A.M.F} {R B : ℝ} (hR : 0 ≤ R) (hy : IsRat w.d y R B) :
    radius y ≤ R :=
  ExpectSumCommExpectConstTheory.rBound_6 w.A.mass hR hy.range

end ArtinLSeries.RampProfiles.DiteEqRightIffIsRatTheory
