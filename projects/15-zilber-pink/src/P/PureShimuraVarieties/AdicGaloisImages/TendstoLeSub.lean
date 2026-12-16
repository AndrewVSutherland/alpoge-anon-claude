import P.PureShimuraVarieties.ProjectiveEmbeddings.TopMulMembership
import P.PureShimuraVarieties.AdicGaloisImages.DegreeEqPow
import P.PureShimuraVarieties.AdicGaloisImages.DirectSumCharpoly
import P.PureShimuraVarieties.ProjectiveEmbeddings.AffineHeightLeAdd
import P.PureShimuraVarieties.AdicGaloisImages.CenterInvariant
import P.PureShimuraVarieties.AdicGaloisImages.ValuationIdentity2
import P.PureShimuraVarieties.AdicGaloisImages.ValuationStrictBound

theorem PureShimura.AdicGaloisImages.tendstoLeSub (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (v : PureShimura.ProjectiveEmbedding.padicAlgCl) (matrixInProof_26 : PureShimura.CoreConditionSpanInsertCondition) (fn : PureShimura.YUCondition) (tendstoGtAtTop_2 : PureShimura.AdelicGaloisAction.ExpSymSubgroupCondition)
    (hk : PureShimura.AdelicGaloisAction.YPairCondition) (pc : PureShimura.AdelicGaloisAction.submoduleInProof_14) (ne : Nonempty PureShimura.EvenAevalIdentityValuationData) (ofRealIdentity : ∀ S, PureShimura.ToRCondition S) : PureShimura.ArithmeticActionToGrpCondition_2 :=
  PureShimura.AdicGaloisImages.topMulMembership PureShimura.AdicGaloisImages.CastNeZeroValInjectiveTheory.supIdentity PureShimura.AdicGaloisImages.B.detNePow PureShimura.AdicGaloisImages.B.canonicalHeights_20 (PureShimura.AdicGaloisImages.PriorityBleLeOfBleEqTrueBleClass.submoduleSpanInProof_27 PureShimura.AdicGaloisImages.PriorityBleLeOfBleEqTrueBleClass.valuationIdentity) PureShimura.AdicGaloisImages.CastNeZeroValInjectiveTheory.affineHeightLeAdd PureShimura.AdicGaloisImages.ContinuousIdMapMatrixApplyTheory.cardEqNatDegree PureShimura.AdicGaloisImages.ContinuousIdMapMatrixApplyTheory.cardGtPts
    PureShimura.AdicGaloisImages.ContinuousIdMapMatrixApplyTheory.finrankBound PureShimura.AdicGaloisImages.C.degreeEqPow (PureShimura.AdicGaloisImages.C.idealInclusion fractionRingAlgebraMap l2Impl s3Impl cardGt)
    v matrixInProof_26 fn tendstoGtAtTop_2 hk pc ne ofRealIdentity
