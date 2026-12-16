import P.PureShimuraBounds.ComplexityPropagation.FinrankLeMinpoly
import P.PureShimuraVarieties.HermitianSymmetricDomains.ValueEqZero2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.TopHidingTheory
open PureShimura PureShimura.L Matrix AckLeAckLtAckRightTheory IntermediateField Module
open PureShimura.Top.U hiding subringInProof_5
open PureShimura.W (aevalIff_2 IsStarProjectionCondition)
variable {F G : Sc} {R n m : ℕ} {D H : Dt}

theorem topIff_9 (g : submoduleCompletion F) (li : CardCondition_2 F) (ssImpl : SSImpl F) (sub : MatrixSubmoduleCondition_4 F) (d : mvPowerSeries_3 D R) {ι π} (s : Top.U.subringInProof_5 D.L H.L ι π) (e : matrixInProof_4 π *ᵥ D.y₀ = H.y₀) :
    ∃ (H' : Dt) (ι' : _) (π' : _), Top.U.subringInProof_5 D.L H'.L ι' π' ∧ matrixInProof_4 π' *ᵥ D.y₀ = H'.y₀ ∧ (mvPowerSeries_3 H' (F^[6] R) ∧ subalgebraInProof_3 (F^[6] R) π' ∧ subalgebraInProof_3 (F^[6] R) ι') ∧
      ∀ x, π' *ᵥ x = 0 ↔ π *ᵥ x = 0 := by
  obtain ⟨d1, d2⟩ := submoduleIff_6.1 d
  obtain ⟨H', β, β', ψ, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof, -⟩ := sub D H _ ι D.y₀ (d1.mono (le1Impl g R))
    (finrankLeMinpoly (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective s.productSubmodules))) s.varLocalHeight ((ssImpl D R _ ⊥ d1).2.1 (by
      rintro x _ ⟨y, rfl⟩; exact ⟨ad H.L ℚ (π *ᵥ x) *ᵥ y, by simp only [mulVecLin_apply, mulVec_mulVec, s.algebraicIndependentElim]⟩))
    (d2.mono (le1Impl g R)) (((s.ofRealIdentity_3 ℝ).algebraicIndependentElim _).trans (by
      rw [mulVec_sub, show mvPolynomialInProof_5 ℝ π *ᵥ aevalIff_2 ι _ = _ from (s.ofRealIdentity_3 ℝ).productSubmodules _, show mvPolynomialInProof_5 ℝ π *ᵥ _ = _ from e, sub_self, valueEqZero, Matrix.mul_zero]))
  have t : Top.U.subringInProof_5 D.L H'.L (ι * β) (β' * π) := ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, s.one, Matrix.one_mul, b4Impl], fun a => by
    rw [← mulVec_mulVec, s.inc, Matrix.mul_assoc ι β, b1Impl.2.2.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc β,
      b3Impl, Matrix.one_mul], fun a => by rw [Matrix.mul_assoc, s.continuousLinearMapProj, ← Matrix.mul_assoc, b2Impl.2.2.1, mulVec_mulVec, Matrix.mul_assoc]⟩
  have q : subringInProof_5 (F (F R)) (ι * β) := aclInProof ▸ phiInProof_2.map (Int.castRingHom ℚ)
  have u := (submoduleIff_6.1 phiInProof).1
  refine ⟨H', _, _, t, by rw [mulIdentity_4, ← mulVec_mulVec, e, ← pointSubmoduleLePow, aevalIff_2, mulVec_mulVec]; exact (congrArg (· *ᵥ _) ((mulIdentity_4 _ _).symm.trans
    ((congrArg matrixInProof_4 b4Impl).trans matrixEqOne))).trans (one_mulVec _), ⟨submoduleMono (up g R 2 6) phiInProof, fun i j => submoduleEqM li (containsSpecialLinear_2 g d.1 5) (u.2.1.trans (up g R 2 5))
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (detNeZero H'.mem).isUnit)) ((subringInProof_329 g u).mono (up g R 4 5))
      (x := (β' * π)ᵀ j) (fun k => ?_) i, q.mono (up g R 2 6)⟩, fun x => ⟨fun a => ?_, fun a => by rw [← mulVec_mulVec, a, mulVec_zero]⟩⟩
  · have := mulMemNonunits g u.1 (((Fintype.card_fin _).trans_le d1.2.1).trans (up g R 0 2)) (M := (ι * β)ᵀ) (fun a b => q b a) (subringInProof_329 g d1)
    rw [t.algebraMapMemV] at this
    exact subringMono (this k j) (up g R 3 5)
  · rw [← Matrix.one_mul π, ← b3Impl, Matrix.mul_assoc, ← mulVec_mulVec, a, mulVec_zero]
theorem topIffSubmoduleMono (h : WithTopCondition F G) (li : CardCondition_2 F) (ssImpl : SSImpl F) (sub : MatrixSubmoduleCondition_4 F) : MatrixSubalgebraCondition_3 G := fun _ R d =>
  let ⟨m, l, E, π, ι, a, b⟩ := valueEqZero_81 _ fun _ _ _ => topIff_9 h.1 li ssImpl sub d
  ⟨m, l, E, π, ι, fun j => ⟨submoduleMono (h.valuationBound_10 R 6) (a j).1.1, (a j).2.1, subringInProof_5.mono (h.valuationBound_10 R 6) (a j).1.2.1, subringInProof_5.mono (h.valuationBound_10 R 6) (a j).1.2.2, (a j).2.2⟩, b⟩

end PureShimuraBounds.ComplexityBounds.TopHidingTheory
