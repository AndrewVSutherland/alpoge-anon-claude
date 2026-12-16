import P.AbcPolynomialMethod.Specialization.MaxFieldWideLeafData
import P.AbcPolynomialMethod.WittRootLifting.CardUnit
import P.AbcPolynomialMethod.GrowthSteps.SubsingletonOrNontrivial
import P.AbcPolynomialMethod.GrowthSteps.AlgebraicClosureIdealMap
import P.AbcPolynomialMethod.GrowthSteps.HCompSubring
import P.AbcPolynomialMethod.GrowthSteps.HstepIsAdmissible
import P.AbcPolynomialMethod.GrowthSteps.ClearHstep
import P.AbcPolynomialMethod.GrowthSteps.HDPowBound
import P.AbcPolynomialMethod.GrowthSteps.HstepCard
import P.AbcPolynomialMethod.GrowthSteps.SizesStep

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm

theorem bGtCardMembership (bGt : MonotoneConditionCondition) (rankLePow : ArithmeticCondition_16)
    (cardMembership : HeightResidueShortCoversData)
    (passInProof : CardConditionArithmeticCondition) (wide : ExplicitInequalitiesEffectiveForm_2) (filterInProof_2 : ExplicitInequalitiesEffectiveForm_3)
    (trueGt : EffectiveFormExplicitInequalities)
    (mvPolynomialDistinct : ExplicitInequalitiesEffectiveForm) (root : ArithmeticCondition_26) (trace : ArithmeticCondition_31)
    (descendsImpl : ArithmeticCondition_29) (cover : ExplicitInequalitiesEffectiveForm_4) (arithmeticEffectiveForm_2 : TaylorExpansionCondition)
    (maxInProof_9 : Arithmetic.RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (AbcPolynomialMethod.towerConstantsSize
        AbcPolynomialMethod.arithmeticInProof_7))
    (pass : BlockSizeCardCondition DiscrNeZeroZsmulEqMulTheory.explicitBounds_14)
    (clear : WittVectorMonotoneTheory.PrimeCharPCondition_52) (elim : WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData) (lifts :
        EffectiveFormSteps.IdealMvPolynomialCondition_9)
    (a : ℕ) : ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a) :=
  bGtLtSuccSelf ⟨bGt, rankLePow, cardMembership, passInProof, wide, filterInProof_2, trueGt, mvPolynomialDistinct, root,
    trace, descendsImpl, cover, arithmeticEffectiveForm_2, cardUnit, subsingletonOrNontrivial,
    algebraicClosureIdealMap, hCompSubring, hstepIsAdmissible, clearHstep,
    hDPowBound, hstepCard, sizesStep⟩
    maxInProof_9 pass clear elim lifts a

end ExplicitBounds.NumberFieldAbc.GrowthSteps
