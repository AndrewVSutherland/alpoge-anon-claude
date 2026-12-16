module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionExpConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairIndepTheory

open AbcStatement

theorem hGAbsImLeNorm : CorollariesCondition_229 := by
  intro wittVector_115 p _ Λ l Y S S' G G' c t s hp hΛ hY hG hG' ht htsImpl
  have hDistGtToNNReal : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → |u.im| ≤ Y + 1 := fun u hu =>
    (Complex.abs_im_le_norm u).trans (hu.trans (by linarith))
  unfold polynomialMvPolynomial_29 hermiteInProof_3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 := wittVector_115 p Λ 0 t (m 0) hp hΛ ht
  have h1 := wittVector_115 p Λ 1 (t + s) (m 1) hp hΛ htsImpl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [((hG.2.2 (m 0)).2 t (hDistGtToNNReal t ht)).2 h0,
    ((hG'.2.2 (m 1)).2 (t + s) (hDistGtToNNReal _ htsImpl)).2 h1]
  simp only [Fin.prod_univ_two, corollariesInProof_170, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end Corollaries.EllipticTranscendence.PeriodPairIndepTheory
