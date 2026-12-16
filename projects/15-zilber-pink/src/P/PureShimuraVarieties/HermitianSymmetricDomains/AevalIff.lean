import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.SubSubSubCancelLeftSInfLeTheory
open Matrix PureShimura.L

theorem yEqZero_12 {D : Dt} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} (h : D.SubSubmoduleCondition U y) :
    ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) → w = 0 := fun _ a k => funext fun j => Rat.cast_eq_zero.1
  (congrFun (wEqZero_2 h _ (submoduleMembership a) (valueEqZero_60 k)) j)

theorem aevalIff_3 : CharZeroIsAlgClosedCondition_26 := by
  intro _ cjImpl matrixInProof_26 S D σ y u U N v m a p
  obtain ⟨u', w, -⟩ := (AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym (S.C D)) σ y y u m).1
  have M := subDep_2 a.1.1
  have l : D.subDep y ≤ U := sInf_le ⟨a.1.2.1, a.1.2.2⟩
  have e : U = D.subDep y ⊔ U ⊓ D.cenImpl (D.subDep y) := le_antisymm (fun z h => by
    obtain ⟨b, b1Impl, b2Impl⟩ := subEqZero_6 _ (yEqZero_12 (submoduleSpanInduction M)) z
    have c := sub_mem h (l b1Impl)
    exact Submodule.mem_sup.2 ⟨b, b1Impl, z - b, ⟨c, cenIff.2 fun x k => yEqZero_12 (submoduleSpanInduction M) _ (a.2 x (l k) _ c) fun t r => by
      rw [vecMulTransposeDotProductMulVecEq, b2Impl _ (M.2.1 x k t r), neg_zero]⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  obtain ⟨v', p', r⟩ := ((AdelicGaloisAction.k D u u' w U U ((congrArg₂ (SupportMonomialCondition u) e e).mpr ((AdelicGaloisAction.k D u u' w _ _
    (cjImpl S D σ y y u m).2.1).2.1 (U ⊓ D.cenImpl (D.subDep y)) (U ⊓ D.cenImpl (D.subDep y)) fun N q a h => ⟨a, h, fun i => matrixInProof_26 D _ σ y u m a
      (submoduleIff_4.1 (submoduleMembership h.2) y M.2.2) N i q⟩).2)).2.2.2.2 le_rfl).2 N v N p ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  rwa [show v' = v from ext_iff_mulVec.2 fun z => AdelicGaloisAction.injectiveMatrix (sub_eq_zero.1 (yEqZero_12 (submoduleSpanInduction a.1) _
    (sub_mem (p'.2 z).1 (p.2 z).1) fun x k => by
      rw [← sub_sub_sub_cancel_left _ _ ((N : ℚ) • zeroLocusGt z), sub_dotProduct, (p.2 z).2 x k, (p'.2 z).2 x k, sub_zero]))] at r

end PureShimura.H.SubSubSubCancelLeftSInfLeTheory
