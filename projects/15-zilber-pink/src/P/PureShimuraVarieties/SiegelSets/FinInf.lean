import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.CardBound
import P.PureShimuraVarieties.SiegelSets.EqvBij

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.submoduleInProof_69
open PureShimura K MonodromyBounds.PbImpl
theorem finInf (cn : AutomorphicForms.BasisAevalIdentityCondition) {F : ℕ → ℕ} (g : submoduleCompletion F) (co : BasisAevalIdentityCondition F) (sz : MatrixIsHomogeneousCondition_2 F) : supportMonomialSubalgebraCondition_2 (casesZero F) := fun D R b s l => by
  obtain ⟨c, -⟩ := ValuationSubringIsTranscendenc.at co g s 0 1
  obtain ⟨z, -⟩ := ValuationSubringIsTranscendenc.at sz g s 0 1
  obtain ⟨_, _, p, -⟩ := (cn D).2.2.2.2
  have s1 := ackBoundZeroLe g s 1
  replace l := (powBoundInProof_22 g R (i := 1) (j := 9) (k := 2)).trans (powBoundInProof_31 g l)
  generalize F^[1] R = r at c z s1 l
  have : mulIdentity (sAImpl s1.1) D.n 0 := ⟨s1.2.1.1⟩
  have k := OfNatLeMemConnectedComponentInTheory.sumLeCard_21 (f := fun (γ : D.subMembership 3) (q : Fin D.n × Fin D.n) => γ.1.1 q.1 q.2) fun γ δ e =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
  have n : ∀ γ : D.subMembership 3, 0 ≤ ∏ q : Fin D.n × Fin D.n, ((1 + |(γ.1.1 q.1 q.2 : ℝ)|) ^ 2)⁻¹ := fun _ => by positivity
  refine ⟨2 * Fintype.card (Fin D.n × Fin D.n), (subgroupEquivEval (sAImpl s1.1) _ 9).trans l, _, (summable_of_sum_le n k).mul_left
    ((1 + r * (1 + r) : ℝ) ^ (2 * Fintype.card (Fin D.n × Fin D.n))), ?_, fun y m γ => ?_⟩
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le n k) (by positivity)).trans (by exact_mod_cast (subgroupEquivEval (sAImpl s1.1)
      ((1 + r * (1 + r)) ^ (2 * Fintype.card (Fin D.n × Fin D.n)) * 4 ^ Fintype.card (Fin D.n × Fin D.n)) 9).trans l)
  obtain ⟨p0, p1, -⟩ := p _ (arithmeticActionMembership γ m)
  rw [← mul_assoc, ← mul_pow]
  refine OfNatLeMemConnectedComponentInTheory.cardBound_229 p0.le fun q => ?_
  have a : |(γ.1.1 q.1 q.2 : ℝ)| ≤ r * ((1 + ‖arithmeticAction γ.1 y‖) * (1 + ‖y‖)) := (z y m).2.2 _ (idealIdentity_26 γ.2).1 q.1 q.2
  nlinarith [mul_le_mul_of_nonneg_right a p0.le, norm_nonneg y, mul_le_mul_of_nonneg_left (add_le_add p1 (c _ (arithmeticActionMembership γ m)).1)
    (by positivity : 0 ≤ r * (1 + ‖y‖))]
end PureShimuraBounds.SiegelSetBounds.submoduleInProof_69
