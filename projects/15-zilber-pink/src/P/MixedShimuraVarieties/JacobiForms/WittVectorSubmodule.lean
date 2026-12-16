import P.MixedShimuraVarieties.JacobiForms.SubringFderivGt
import P.MixedShimuraVarieties.JacobiForms.MulVecSubLow
import P.MixedShimuraVarieties.JacobiForms.ArithmeticActionIdentity

set_option autoImplicit false
namespace MixedShimura.Sc
open PureShimura MixedShimura.SeparatingForms MixedShimura.ModelSequenceOfBlowupsCondition Set
theorem wittVectorSubmodule (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (subringInProof_19 : subringInProof_16) (d : SubMembershipIsFormCondition) (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) (auImpl : SubfieldCountableCondition) (gp : AddSubgroupMatrixCondition)
    (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition) (psImpl : ClosedFormsCondition) (em : MinpolyIdentityFinrankCondition) : ClosedConditionFormsCondition_3 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, μ, m, u1, primrecGtUnpair, wittVector, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨l, finrankEqProd, -, vAddRingChar⟩ := submoduleInProof_6.submoduleInProof_442 a n D μ₀ h₀ g r B 𝔲 e U μ m u1 primrecGtUnpair wittVector
  refine closedConditionForms a y subringInProof_19 d t lc fderivGt al auImpl gp totalDegreeIffEval fx im psImpl h₀ e finrankEqProd (fun _ u => u.1) vAddRingChar ⟨μ, m, by simp⟩
    (fun s u p v => ⟨((auImpl n D μ₀ h₀).2.1 p v.1).1 s (sMembership_4 u), ?_⟩) ar
  rw [fEqFinrank.algebraicIndependentEqZero v.1 u, add_sub_right_comm]
  exact add_mem v.2 (Submodule.span_mono (image_mono primrecGtUnpair) u)
end MixedShimura.Sc
