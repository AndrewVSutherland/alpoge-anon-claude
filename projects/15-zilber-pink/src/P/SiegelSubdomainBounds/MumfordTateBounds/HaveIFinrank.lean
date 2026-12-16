import Mathlib
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleCompletionCondition
import P.PureShimuraBounds.PolydiscPointCounting.Nonnegative

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory

theorem ackInProof_22 {R R' : ℕ} {x : ℂ} (h : IsAlgebraicSubringCondition R x) (l : R ≤ R') : IsAlgebraicSubringCondition R' x := by
  obtain ⟨P, p0, p1, p2, p3Impl⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), p3Impl⟩

theorem ackAckMonoRightLe (R : ℕ) : A 1 R ≤ A 3 R := by
  show ack 6 R ≤ ack 6 (ack 6 (ack 6 R))
  exact ack_mono_right 6 ((lt_ack_right 6 R).le.trans (lt_ack_right 6 _).le)

theorem haveIFinrank : IntermediateFieldContainsSpecial := by
  intro R k z _ hf hr hz hH
  haveI := hf
  have l : (Module.finrank ℚ k : ℝ) ≤ Real.exp R :=
    (Nat.cast_le.2 hr).trans (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact ackInProof_22 (PureShimura.AevalIdentityDenseConditionCondition.P.coeffGt (PureShimura.AevalIdentityDenseConditionCondition.P.asIdealEqP hH hz l) le_rfl) (ackAckMonoRightLe R)

end PureShimuraBounds.MatrixNatCastNatAbsTheory
