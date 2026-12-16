import P.PureShimuraVarieties.ShimuraDatumOperations.FwdE
import P.SiegelModularVarieties.SiegelComplexStructures.DvdRflAlg
import P.SiegelModularVarieties.SiegelComplexStructures.ConjOfAssociativeAlgebra2

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace colIdentityMemValuationSubring

theorem submoduleMatrixMap : TendstoFilterCondition → InlInrCondition_2 := fun _ => constantCoeffEqAdd_3
theorem submoduleMatrixMap_4 : TendstoFilterCondition → USymplecticGroupCondition → CoreConditionToRCondition → addSubgroupToAffine := coeffEqF
theorem submoduleMatrixMap_2 : InlInrCondition_2 → InlInrCondition_3 → addSubgroupToAffine → MvPolynomialAlgebraicNumbers := coeffEqConstantCoeff
theorem submoduleMatrix_81 : MatrixCoreConditionCondition_2 := castMulVecLin
theorem submoduleMatrixMap_3 : SubmoduleFinrankCondition → MatrixCoreConditionCondition_2 → fEqFinrank := fun _ => c3Impl
theorem submoduleMatrix_134 : TendstoFilterCondition → SymplecticGroupSubDepCondition → IsCompactRelBoundCondition → submoduleMatrix_4 → CoreConditionRingEquivCondition → InlInrCondition_2 → LieSubmoduleSubmoduleCondition_6 → MvPolynomialAlgebraicNumbers → F.FlipClosedCondition → logHeightDistinct := ofNatCond
theorem submoduleMatrixMap_6 : TendstoFilterCondition → SubmoduleFinrankCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleCondition → LieValuationPrimesCondition → addSubgroupToAffine → C2Impl → MatrixCoreConditionCondition_2 → fEqFinrank → matrixLeSubmodule := fun _ _ _ => ofNatCond_2
theorem submoduleMatrix_114 : TendstoFilterCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → IsOpenSubmoduleSubmoduleCondition → submoduleMatrix_4 → CoreConditionRingEquivCondition → CharZeroCardCondition → LieSubmoduleSubmoduleCondition_6 → MvPolynomialAlgebraicNumbers → logHeightDistinct → matrixLeSubmodule → F.FlipClosedCondition → evalNeEvalEval :=
  fun a b c d e f _ => dvdRflAlg a b c d e f
theorem submoduleMatrix_125 : TendstoFilterCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → SymplecticGroupSubDepCondition → IsCompactRelBoundCondition → submoduleMatrix_4 → LieSubmoduleSubmoduleCondition_6 → addSubgroupToAffine → MvPolynomialAlgebraicNumbers → fEqFinrank → logHeightDistinct → evalNeEvalEval → F.FlipClosedCondition → xMemCard :=
  fun a b c d e _ => dvdRflMk a b c d e
theorem conjAllMap_3 : TendstoFilterCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → SymplecticGroupSubDepCondition → IsCompactRelBoundCondition → addSubgroupToAffine → C2Impl → fEqFinrank → evalNeEvalEval → derivativeEqSubmodule := htFinrankBound
theorem conjAllMap : SubmoduleFinrankCondition → ModelSequenceOfBlowupsCondition → CoreConditionToRCondition → addSubgroupToAffine → MatrixCoreConditionCondition_2 → CardMvPolynomialCondition := fun _ _ => mkHu
theorem conjAllMap_2 : EtaleCoordinatesIsOpenCondition → TorCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → LieSubmoduleSubmoduleCondition_3 → LieClosureCondition → CountableCondition → addSubgroupToAffine → fEqFinrank → xMemCard → derivativeEqSubmodule → CardMvPolynomialCondition → LieValuationPrimesCondition_2 := conj
theorem all (o : FaceProveClosedDistanceConstraints) : FaceProveClosedDistanceConstraints :=
  { o with submoduleMatrixMap := submoduleMatrixMap, submoduleMatrixMap_4 := submoduleMatrixMap_4, submoduleMatrixMap_2 := submoduleMatrixMap_2, submoduleMatrix_81 := submoduleMatrix_81, submoduleMatrixMap_3 := submoduleMatrixMap_3, submoduleMatrix_134 := submoduleMatrix_134, submoduleMatrixMap_6 := submoduleMatrixMap_6, submoduleMatrix_114 := submoduleMatrix_114,
           submoduleMatrix_125 := submoduleMatrix_125, conjAllMap_3 := conjAllMap_3, conjAllMap := conjAllMap, conjAllMap_2 := conjAllMap_2 }

end colIdentityMemValuationSubring
end SiegelModularVarieties
