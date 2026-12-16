import P.SiegelModularVarieties.ThetaCharacteristicMaps.FormsNcardCondition
import P.SiegelModularVarieties.ThetaCharacteristicMaps.RedAddBound
import P.SiegelModularVarieties.ThetaCharacteristicMaps.MkIffMatchScalars
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem cardMembership (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (red : SubmoduleIsHomogeneousCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition)
    (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) (hCardBound_3 : LieCondition) (cardFactorial_4 : SubmoduleSpanCondition_6) (ms : submoduleFrame_5) (evalIdentity_55 : LieIntegralBoundCondition_2) (memSupportIffCoeffSum : LieSubmoduleSubmoduleCondition_2) :
    SubLieCondition ∧ SubmoduleFinrankCondition_2 ∧ SubBaseVarCondition ∧ CoeffMembershipCondition ∧ SubmonoidConditionLieCondition ∧ SubNumberFieldCondition ∧ EffectiveLieBounds.SubmoduleSpanCondition_37 ∧ ExpLieCondition.SubmoduleSubmoduleLieCondition_2 :=
  have F : frameInProof := ⟨l1, l2Impl, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, modelInProof_5, hCardBound_3⟩
  ⟨arithmeticActionIdentity_3 F, aevalDistinct F, prodImage F memSupportIffCoeffSum, redAddBound F logLeMul addBound_3 dimInProof_3 red lieInProof_5 ms evalIdentity_55 cardFactorial_4, powBoundInProof_878 F expLeNorm, cardInlInr F logLeMul lieInProof_5, comapInProof_3 F logLeMul, subSubmodule F⟩

end OptimalSubvarieties.ThetaGaloisOrbits.G
