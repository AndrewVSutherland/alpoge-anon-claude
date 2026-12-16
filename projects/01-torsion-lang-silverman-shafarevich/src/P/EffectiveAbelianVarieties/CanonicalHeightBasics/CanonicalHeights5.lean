import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.AckAckSuccSucc
set_option autoImplicit false

open CanonicalHeights.P.AckStrictMonoRightMulLePowTheory in
theorem CanonicalHeights.P.canonicalHeights_6 : CanonicalHeights.FactorialAckCondition := by
  unfold CanonicalHeights.FactorialAckCondition CanonicalHeights.mapDomainEqDegree
  exact ⟨fun _ _ _ _ a b => mono (by omega) (by omega), fun _ _ => le _ _, fun _ _ _ h => cardEqAlgebraMap h (by omega), fun _ _ _ => aevalIdentity_5 _ _ (by omega),
    fun _ a _ p => maximalIdealIdentity_2 (by omega) p, fun j R a b => ⟨aevalIdentity_8 j R, powEqDet (by omega) a b⟩⟩
