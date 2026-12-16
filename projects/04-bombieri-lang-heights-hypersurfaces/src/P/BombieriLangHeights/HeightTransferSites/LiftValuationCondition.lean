import P.BombieriLangHeights.HeightTransferSites.LocalResolutionDataNeZero
import P.BombieriLangHeights.HeightTransferSites.BinaryPolynomialGt
import P.BombieriLangHeights.HeightTransferSites.NormalBGt
import P.BombieriLangHeights.HeightTransferSites.FactorialBoundLogPos
import P.MilnorWoodMethod.GoodReductionHeights.Genus
import P.BombieriLangHeights.HeightTransferSites.HaveIIsFractionRing
import P.BombieriLangHeights.HeightTransferSites.IsLocalRingEssFiniteType

namespace Arithmetic.HeightTransfer

open V.EffectiveForm MilnorWood MilnorWood.Cone AbelianHeights.Neron.NumberFieldSubalgebraCondition_6

theorem valuationConditionAlgebraMap_3 : ValuationCondition const := by
  have eq : const = jump^[14] V.EffectiveLogDerivatives.jumpAck := by
    rw [const, V.EffectiveLogDerivatives.jumpAck, ← Function.iterate_add_apply]
  rw [eq]
  exact Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.hconstJumpBaseHG.1.valuationConditionEffectiveForm 14

theorem denNumNormalBGt {G : ℕ → ℕ} (h₀ : ValuationCondition G) : IsDomainIsNoetherianRingCondition :=
  have t := TupleHeightInequality.denNum (h₀.valuationConditionEffectiveForm 3) fun _ h => liftConditionHmonoHG _ _ ⟨h₀, h⟩
  normalBGt (fun B => NumberFieldSubalgebraCondition_12.isIntegrallyClosedInProof_7 ℚ B) haveIIsFractionRing
    (Cone.filterInProof_2.divisors Cone.filterInProof_2.present
      (TupleHeightInequality.filterInProof_2.liftCondition_59 t.langInProof_3 t.generatorInProof t.langInProof_2)
      (TupleHeightInequality.filterInProof_2.liftCondition_62 t.generatorInProof t.dual t.ext))

theorem hglueHleadHlCommon : TopologicalSpaceSpaceCondition_2 :=
  have baseIdealMembership := hglueHlead compactnessRegSpecialise (hlCommon compactnessRegSpecialise) (isomorphicDifferentiableOn compactnessRegSpecialise)
  binaryPolynomialGt compactnessRegSpecialise (lenInProof_6 compactnessRegSpecialise (univImage_9 compactnessRegSpecialise)) (subsetAdjoinDivNeZero compactnessRegSpecialise) valuationValuationLeOneIff
    (hlCommon compactnessRegSpecialise) baseIdealMembership (consCGt compactnessRegSpecialise) (hglueHzero compactnessRegSpecialise baseIdealMembership) (denNumNormalBGt valuationConditionAlgebraMap_3)

theorem liftValuationCondition : ComputableJumpCondition_2 :=
  have lift : ∀ {G}, ValuationCondition G → Lift G (jump G) := fun h => ⟨h, h.powLeJump (i := 1) (by norm_num)⟩
  ⟨computableConst _ localResolutionDataNeZero.1, logPosSec hglueHleadHlCommon (lift valuationConditionAlgebraMap_3) localResolutionDataNeZero.2.1,
    factorialBoundLogPos hglueHleadHlCommon (lift valuationConditionAlgebraMap_3) localResolutionDataNeZero.2.2⟩

end Arithmetic.HeightTransfer
