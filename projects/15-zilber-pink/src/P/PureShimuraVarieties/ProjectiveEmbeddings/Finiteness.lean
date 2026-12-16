import P.PureShimuraVarieties.ProjectiveEmbeddings.CardEqGenus
import P.PureShimuraVarieties.ProjectiveEmbeddings.ThreePosUnfold
import P.PureShimuraVarieties.ProjectiveEmbeddings.RingHomBound
import P.PureShimuraVarieties.ProjectiveEmbeddings.IsHomogeneousEqEval
import P.PureShimuraVarieties.ProjectiveEmbeddings.IdealEqLog
import P.PureShimuraVarieties.ProjectiveEmbeddings.SumMemMap
import P.PureShimuraVarieties.ProjectiveEmbeddings.ExistsAddSubgroup
import P.PureShimuraVarieties.ProjectiveEmbeddings.MulMulMulCommForallMemRange
import P.PureShimuraVarieties.ProjectiveEmbeddings.CcOfRealHom
import P.PureShimuraVarieties.ProjectiveEmbeddings.AsIdealEqP
import P.PureShimuraVarieties.ProjectiveEmbeddings.ClosedConditionDimHSEq
import P.PureShimuraVarieties.ProjectiveEmbeddings.DetMatrixMatrix

set_option autoImplicit false
namespace PureShimura.ProjectiveEmbedding

theorem addSubmonoidInProof_3 (v : padicAlgCl) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (zp : ZilberPink) (ofRealIdentity : ∃ S, ToRCondition S) : RothCondition :=
  all v (repEqZero.ringHomBound v.k1Impl v.k2Impl v.kroneckerMapEqTrace) (CommuteDiagonalDiagonalMapTheory.isHomogeneousEqEval_3 v.auImpl v.a2 v.n1 v.kroneckerMapEqTrace v.k3 v.p2 v.p3Impl v.mulVecAddMulVecSmul) (CommuteDiagonalDiagonalMapTheory.evalEqFderiv v.n1) (LtRootMultiplicityIffIsRootIterateTheory.idealEqLog v.lv v.ho v.nu)
    (LtRootMultiplicityIffIsRootIterateTheory.sumMemMap v.lv v.fr v.ho) LtRootMultiplicityIffIsRootIterateTheory.existsAddSubgroup (LtRootMultiplicityIffIsRootIterateTheory.spanIdentity_17 v.addBound_3 v.dimInProof_3 v.dimInProof_2 v.dimInProof_5 v.oneLtLog v.smImpl) (CommuteDiagonalDiagonalMapTheory.isTranscendenceBasisEqTrdeg v (mvPolynomialInProof_2.algebIdentityAevalElim v.lv ch v.ho v.nu))
    (repEqZero.asIdealEqP v) (closedConditionDimHSEq v.n1) (LtRootMultiplicityIffIsRootIterateTheory.detMatrixMatrix v (LtRootMultiplicityIffIsRootIterateTheory.sumMemMap v.lv v.fr v.ho)) zp ofRealIdentity
theorem finiteness (v : padicAlgCl) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (zp : ZilberPink) (ofRealIdentity : ∃ S, ToRCondition S) : MatrixHcritCondition := fun n L J Γ m a =>
  ⟨ofRealIdentity.elim fun _ => maxIdentitySubfieldIff (D := ⟨n, L, J, m⟩) v a (LtRootMultiplicityIffIsRootIterateTheory.idealEqLog v.lv v.ho v.nu) (LtRootMultiplicityIffIsRootIterateTheory.sumMemMap v.lv v.fr v.ho) LtRootMultiplicityIffIsRootIterateTheory.mulBoundExistsLe,
    cardEqGenus (D := ⟨n, L, J, m⟩) v a (addSubmonoidInProof_3 v ch zp ofRealIdentity n L J Γ m a).2.2.2.1,
    threePosUnfold v zp (maxIdentity (D := ⟨n, L, J, m⟩) v a)⟩

end PureShimura.ProjectiveEmbedding
