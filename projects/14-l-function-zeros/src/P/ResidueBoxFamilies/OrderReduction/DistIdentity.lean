module

public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PairwiseDisjointTheory.PairwiseNodupToListTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distIdentity_97 {σ : Type} [Fintype σ] {J : σ → Finset MixedAlphabetIndex}
    (hJImpl : Pairwise fun i j => Disjoint (J i) (J j)) {x x' : σ → w.A.M.F}
    (hx : ∀ i, RenamingDisjointCondition (J i) (x i) ∧ (x i).firstMoment = 0) (hx' : ∀ i, RenamingDisjointCondition (J i) (x' i) ∧ (x' i).firstMoment = 0) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  classical
  have h := ZeroFreeHalfPlane.pairwiseEqDist J x x' (fun i => (hx i).1) (fun i => (hx' i).1) (fun i => (hx i).2)
    (fun i => (hx' i).2) Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hJImpl hac)
  rw [← Finset.sum_map_toList]
  exact h

end ArtinLSeries.PairwiseDisjointTheory.PairwiseNodupToListTheory
