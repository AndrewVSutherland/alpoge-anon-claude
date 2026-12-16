import P.PureShimuraVarieties.SymplecticEmbeddings.FromBlocksCondition
import P.SiegelModularVarieties.ThetaCharacteristicMaps.GeneralPosition
import P.SiegelModularVarieties.ThetaCharacteristicMaps.FromBlocksCondition
set_option autoImplicit false

namespace SiegelModularVarieties.ThetaGaloisAction

theorem coefficientNormInProof_22 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (hB : SubringBaseCondition) (hC : FromBlocksCondition) : FromBlocksUCondition := generalTypeLeAdjoin l1 l2Impl hB hC
theorem coefficientNormInProof_42 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) : USymplecticGroupCondition := uAevalIdentity l1 l2Impl
theorem coefficientNormInProof_56 (l1 : coefficientNormImpl) : CoreConditionToRCondition := fderivIdentityTgt l1
theorem coefficientNormInProof_55 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) : CoreConditionRingEquivCondition := srcTgt l1 l2Impl
theorem conclusionInProof_3 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (h : FromBlocksUCondition) : InlInrCondition_3 := fun _ _ τ τ' u hm N hN τ₁ h₁ =>
  existsCoreCondition l1 l2Impl h τ τ' u hm N hN τ₁ h₁
theorem conclusionInProof_11 : InlInrCondition_2 := fun _ => ⟨addEqInl, posOfMulPosLeftMulLtMulOfPosRight⟩

end SiegelModularVarieties.ThetaGaloisAction
