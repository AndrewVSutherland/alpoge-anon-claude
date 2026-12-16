import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition

namespace Arithmetic.FunctionFieldCurves

structure SubmoduleZModSubfieldModulesData : Prop where
  aevalEqAlgebraMap : CardInjectiveSupportMonomialPrimes
  spanRange_3 : CardInjectiveSupportMonomialPrimes → NormValuationMeanVData
  heightInProof_16 : CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → ValuationDerivationCondition
  loc : GroundImpl → ValuationSubringOverCondition_2
  formsImpl : GroundImpl → ValuationSubringOverCondition_2 → SpaceContinuousOnCondition ∧ (GenusConditionEtaleCoordinates_2 → GenusConditionSubmoduleCondition)
  groundInProof : GroundImpl → ValuationSubringOverCondition_2 → SpaceContinuousOnCondition → SkelGaussSumVertexParData ∧ TopIdentityCondition ∧ (MvPolynomialIsPreconnectedCondition → GenusConditionEtaleCoordinates_2 → GenusConditionEtaleCoordinates)
  nodal : GroundImpl → ValuationSubringOverCondition_2 → SpaceContinuousOnCondition → SkelGaussSumVertexParData → MvPolynomialIsPreconnectedCondition ∧ GenusConditionEtaleCoordinates_2
  trace : CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → RangeBoundGenusCondition → GenusConditionSubmoduleCondition → GenusConditionEtaleCoordinates_2 → GenusConditionEtaleCoordinates →
    FrameDerivationCondition ∧ DerivativeCondition ∧ GenusConditionDerivationCondition ∧ GenusConditionDeltaCondition
  height : CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → GenusConditionSubmoduleCondition → GenusConditionEtaleCoordinates → GenusConditionDeltaCondition → PositivityImpl
  algebraicIndependentIdentity : CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → SkelGaussSumVertexParData → TopIdentityCondition → SubgroupCoreConditionCondition → GenusConditionSubmoduleCondition → FrameDerivationCondition → GenusConditionDeltaCondition → PositivityImpl → SubgroupEquivBoxPminData
  age : CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → SkelGaussSumVertexParData → MvPolynomialIsPreconnectedCondition → GenusConditionEtaleCoordinates → SubgroupCoreConditionCondition → GenusConditionSubmoduleCondition → FrameDerivationCondition → GenusConditionDerivationCondition →
    DerivativeCondition → GenusConditionDeltaCondition → PositivityImpl → SubgroupEquivBoxPminData → CountImpl
  pair : CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → FrameDerivationCondition → PositivityImpl → CountImpl → Core
  field : CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → (Core → NumberFieldFinrankCondition_5) ∧ GenusLogBoundCondition ∧ FilterConditionCondition_4

structure ArithmeticGenusCondition : Prop where
  bound : NumberFieldFinrankCondition_5
  ageInProof : GenusLogBoundCondition
  ageInProof_2 : FilterConditionCondition_4
  intermediateFieldAlgebraicNumbers : GenusConditionEtaleCoordinates
  connected : MvPolynomialIsPreconnectedCondition
  toLexInProof_2 : GenusConditionSubmoduleCondition
  pairing : FrameDerivationCondition
  heightInProof_2 : GenusConditionDeltaCondition
  positivity : PositivityImpl
  slope : SubgroupEquivBoxPminData
  formsImpl : SubgroupCoreConditionCondition
  heightInProof_11 : RangeBoundGenusCondition
  model : SkelGaussSumVertexParData
  nodal : GenusConditionEtaleCoordinates_2

theorem SubmoduleZModSubfieldModulesData.factorialConditionMonicCondition (h : SubmoduleZModSubfieldModulesData) : ArithmeticGenusCondition :=
  have c := h.aevalEqAlgebraMap
  have a := h.spanRange_3 c
  have G : GroundImpl := ⟨c, a, h.heightInProof_16 c a⟩
  have K := h.loc G
  have W := (h.formsImpl G K).1
  have S := h.groundInProof G K W
  have n := h.nodal G K W S.1
  have b := (h.formsImpl G K).2 n.2
  have s := S.2.2 n.1 n.2
  have t := h.trace c a S.1 W.formsImpl W.heightInProof_11 b n.2 s
  have p := h.height c a S.1 W.formsImpl b s t.2.2.2
  have l := h.algebraicIndependentIdentity c a S.1 S.2.1 W.formsImpl b t.1 t.2.2.2 p
  have f := h.field c t.1
  ⟨f.1 (h.pair c a b t.1 p (h.age c a S.1 n.1 s W.formsImpl b t.1 t.2.2.1 t.2.1 t.2.2.2 p l)), f.2.1, f.2.2, s, n.1, b,
    t.1, t.2.2.2, p, l, W.formsImpl, W.heightInProof_11, S.1, n.2⟩

end Arithmetic.FunctionFieldCurves
