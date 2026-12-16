module

public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.RationalPointApproximation.StepIntegrals.SublatticeSub

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PairwiseDisjointTheory.PairwiseNodupToListTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem expIdentity_109 {N : ℕ} {J : Fin N → Finset MixedAlphabetIndex} (hJImpl : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} {R : ℝ} (hu : ∀ i, w.A.IsFiniteStepGenerated (u i)) (hR : ∀ i, StepCondition (u i) R)
    (hw : ∀ i a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(boxSum Finset.univ u).rankMeasure = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).rankMeasure := by
  have h := (IntegralDiracIntegralProdMulTheory.nodupEqExp hJImpl hu hw s Finset.univ.toList (Finset.nodup_toList _)).2.2
  rw [Finset.prod_map_toList] at h
  exact h

end ArtinLSeries.PairwiseDisjointTheory.PairwiseNodupToListTheory
