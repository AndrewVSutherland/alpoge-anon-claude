import P.AbcRelativeForms.GrowthFunctionSizes.MaxFieldWideLeafData
import P.AbcRelativeForms.TaylorHenselLifting.CardUnit
import P.AbcRelativeForms.TaylorHenselLifting.SubsingletonOrNontrivial
import P.AbcRelativeForms.TaylorHenselLifting.AlgebraicClosureIdealMap
import P.AbcRelativeForms.TaylorHenselLifting.HCompSubring
import P.AbcRelativeForms.TaylorHenselLifting.HstepIsAdmissible
import P.AbcRelativeForms.TaylorHenselLifting.ClearHstep
import P.AbcRelativeForms.TaylorHenselLifting.HDPowBound
import P.AbcRelativeForms.TaylorHenselLifting.HstepCard
import P.AbcRelativeForms.TaylorHenselLifting.SizesStep

namespace Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations

theorem bGtCardMembership (bGt : MonotoneConditionCondition) (rankLePow : ArithmeticCondition_16) (cardMembership : HeightResidueShortCoversData)
    (passInProof : CardConditionArithmeticCondition) (wide : ExplicitInequalitiesEffectiveForm_2) (filterInProof_2 : ExplicitInequalitiesEffectiveForm_3) (trueGt : EffectiveFormExplicitInequalities)
    (mvPolynomialDistinct : ExplicitInequalitiesEffectiveForm) (root : ArithmeticCondition_26) (trace : ArithmeticCondition_31)
    (descendsImpl : ArithmeticCondition_29) (cover : ExplicitInequalitiesEffectiveForm_4) (arithmeticEffectiveForm_2 : TaylorExpansionCondition)
    (maxInProof_9 : RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (AbcPolynomialMethod.towerConstantsSize AbcPolynomialMethod.arithmeticInProof_7)) (pass : BlockSizeCardCondition blockSize)
    (clear : WittTaylorExpansion.PrimeCharPCondition_8) (elim : WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData) (lifts : IdealMvPolynomialCondition_9)
    (sizes : FinitePlaceCoreTheory.NumberFieldInfinitePlaceCondition_4) (a : ℕ) : ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a) :=
  bGtLtSuccSelf ⟨bGt, rankLePow, cardMembership, passInProof, wide, filterInProof_2, trueGt, mvPolynomialDistinct, root, trace, descendsImpl,
    cover, arithmeticEffectiveForm_2, cardUnit, subsingletonOrNontrivial, algebraicClosureIdealMap, hCompSubring,
    hstepIsAdmissible, clearHstep, hDPowBound, hstepCard, sizesStep⟩
    maxInProof_9 pass clear elim lifts sizes a

end Arithmetic.V.GrowthSteps
