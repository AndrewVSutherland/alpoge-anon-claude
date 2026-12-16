import P.PureShimuraVarieties.ProjectiveEmbeddings.Top
import P.PureShimuraVarieties.ProjectiveEmbeddings.ThreePosSep
import P.PureShimuraVarieties.ProjectiveEmbeddings.DenIdentityRankMulEqLeftOfIsUnit
import P.PureShimuraVarieties.ProjectiveEmbeddings.LogHeightBound
import P.PureShimuraVarieties.ProjectiveEmbeddings.IdealEqLog
import P.PureShimuraVarieties.ProjectiveEmbeddings.ExistsAddSubgroup
import P.PureShimuraVarieties.ProjectiveEmbeddings.CcOfRealHom

set_option autoImplicit false
namespace PureShimura.AdicGaloisImages

theorem topMulMembership (em : IsAlgClosedAlgCondition) (oneLtValuation : PrimeAddSubmonoidCondition) (hu : AddSubgroupSubmoduleCondition_2) (topEquivFin : IntegralBoundCenCondition) (avImpl : LamSurjectiveCondition) (rtImpl : PolynomialIsIntegralCondition) (discriminantDeriv : IsAlgClosedCondition_2) (submoduleInProof_2 : MvPolynomialExpCondition) (ap : SubmoduleCardCondition_2) (cl : SubringNumberFieldCondition)
    (v : ProjectiveEmbedding.padicAlgCl) (matrixInProof_26 : CoreConditionSpanInsertCondition) (fn : YUCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (hk : AdelicGaloisAction.YPairCondition) (pc : AdelicGaloisAction.submoduleInProof_14) (ne : Nonempty EvenAevalIdentityValuationData) (ofRealIdentity : ∀ S, ToRCondition S) : ArithmeticActionToGrpCondition_2 :=
  top em oneLtValuation hu topEquivFin avImpl ne fun S => have g := mulMembership v.lv matrixInProof_26 S
    ⟨g, primrecEqAdd rtImpl discriminantDeriv submoduleInProof_2 (denIdentityRankMulEqLeftOfIsUnit v.lv fn tendstoGtAtTop_2) S g (subfieldMem S (logHeightBound ap cl S g
      (weierstrassPIdentity v hk pc (ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory.idealEqLog v.lv v.ho v.nu) ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory.mulBoundExistsLe ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory.existsAddSubgroup (ofRealIdentity S))))⟩

end PureShimura.AdicGaloisImages
