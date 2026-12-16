import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module

theorem expSym_8 {n M : ℕ} {A B : FlipCondition n ℤ} (C : FlipCondition n ℤ) (h : expSym M A B) : expSym M (C * A) (C * B) := fun i j => by
  rw [← mul_sub, mul_apply]
  exact Finset.dvd_sum fun k _ => (h k j).mul_left _
theorem arithmeticActionIdentity {n : ℕ} (γ δ : memPts n) (S : Set (MatrixMvPolynomialCondition n ℝ)) : arithmeticAction (γ * δ) '' S = arithmeticAction γ '' (arithmeticAction δ '' S) := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [arithmeticAction, arithmeticAction, arithmeticAction, mulVec_mulVec, ← idealIdentityIdentity_2]
theorem arithmeticActionEqEval {n : ℕ} (S : Set (MatrixMvPolynomialCondition n ℝ)) : arithmeticAction 1 '' S = S :=
  (Set.image_congr fun x _ => (congrArg (· *ᵥ x) idealIdentityEqOne).trans (one_mulVec x)).trans S.image_id'

theorem canonicalHeights : F.CanonicalHeightsImpl := by
  refine fun D M => ⟨fun γ => ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩, fun γ h => ⟨(rank_of_isUnit _
    ⟨⟨_, _, (idealIdentityIdentity γ).1, (idealIdentityIdentity γ).2⟩, rfl⟩).trans (Fintype.card_fin _), rfl, idealIdentityIdentity_3 h, fun y a => h.2.le ⟨y, a, ?_⟩⟩⟩
  · induction h using Subgroup.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨⟨fun x => by simp, arithmeticActionEqEval _⟩, fun i j => by simp⟩
    | mul γ δ _ _ h h' => exact ⟨⟨MvPolynomialIsHomogeneousCondition.mul h.1.1 h'.1.1, by rw [arithmeticActionIdentity, h'.1.2, h.1.2]⟩, fun i j => by
        simpa using dvd_add (expSym_8 γ.1 h'.2 i j) (h.2 i j)⟩
    | inv γ _ h => exact ⟨⟨MvPolynomialIsHomogeneousCondition.fderivIdentity h.1.1 γ.mul_inv, (congrArg _ h.1.2.symm).trans (by
        rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval])⟩, fun i j => by
        have := expSym_8 γ⁻¹.1 h.2 i j
        rwa [γ.inv_mul, mul_one, Matrix.sub_apply, dvd_sub_comm] at this⟩
  · exact congrArg (· *ᵥ y) (Matrix.ext fun i j => (Rat.cast_intCast _).symm)

end PureShimura.L
