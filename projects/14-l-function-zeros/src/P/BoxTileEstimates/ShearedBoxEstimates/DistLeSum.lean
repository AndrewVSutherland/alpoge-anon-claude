module

public import P.RationalPointApproximation.FamilyOperations.SupportMonomialLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DistCommDistTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ArtinLSeries.BoxTileEstimates

theorem distLeSum_5 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {m : ℕ} (D : BinaryForms.Data w.A.M m) (R : ℕ) (hR : ∀ u, D.R u = R)
    (X : Fin m → w.A.M.F) (t : Fin m → ℝ≥0) (ht : ∀ u, 1 ≤ t u) (ρ B o : Fin m → ℝ)
    (hX : ∀ u, w.IsHomogeneousSubalgebraCondition (X u) (ρ u) (B u) (o u)) (hAddLeFoldl : ∀ u, t u * (ρ u + o u) + 4 ≤ R)
    (hz : ∀ u, D.z u = BinaryForms.roundedTruncation R (t u • X u)) :
    ∃ D' : BinaryForms.Data w.A.M m, D'.g = D.g ∧ D'.R = D.R ∧ (∀ u, w.A.IsFiniteStepGenerated (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ t u * B u) ∧ (∀ u, dist (D'.z u) (t u • X u) ≤ t u * o u + 4) ∧
      ∀ p : ℚ × ℚ, p ≠ 0 → dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) ≤ ∑ u, (3 * (t u * o u) + 10) := by
  have hs := fun u => DivInvEqMulInvLeOneOfOneLeTheory.supportMonomialLeDist_4 (hX u) (ht u) (hAddLeFoldl u)
  choose z hzI iooCarrier_4 hzDImpl distMvPolynomial hzi using hs
  have hint : ∀ u, BinaryForms.IsIntegerStepWithin (z u) (D.R u) := fun u => by rw [hR u]; exact hzI u
  let D' : BinaryForms.Data w.A.M m := ⟨D.g, D.det, D.pairwise_point_ne, z, D.R, hint⟩
  have hg : D.g = D'.g := rfl
  refine ⟨D', rfl, rfl, iooCarrier_4, hzDImpl, distMvPolynomial, ?_⟩
  intro p hp
  refine (BinaryForms.distBound_11 D D' hg p hp).trans (Finset.sum_le_sum fun u _ => ?_)
  show dist (D.z u) (z u) ≤ _
  rw [hz u, dist_comm]
  exact hzi u

end ArtinLSeries.BoxTileEstimates.DistCommDistTheory
