import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition
import P.VojtaSharpForm.GermDepthBounds.Depth
import P.EffectiveVojtaInequality.UltrafilterFrames.BallEtaleSizedIteratesData

namespace Arithmetic.V.SharpForm
open Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm

structure BoundedParametersOneExtensionData : Prop where
  arithmeticInProof_17 : MonotoneConditionCondition
  bounded : MvPolynomialBoundedDegreeCondition
  parameters : ∀ a, CharZeroMvPolynomialCondition_4 a (arithmeticInProof a)^[81]
  maximalIdealEqLog : UltrafilterLogDerivatives.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4
  mvPolynomialIffEval : One.MatrixPrimeCondition_2
  minpoly : EffectiveLogDerivatives.mvPolynomialMatrix.NumberFieldMinpolyCondition
  infinitePlaceMult : CharZeroCondition.NumberFieldInfinitePlaceCondition_2
  quot : IntermediateFieldSubmoduleMatrixData NumberFieldQuotOfSizeCondition
  tangent : IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_9
  root : IntermediateFieldSubmoduleMatrixData LangImpl.NumberFieldPolynomialCondition

structure DualErrConditionExtensionData : Prop where
  maximalIdealEqLog : CompleteVarieties.NumberFieldPlaceCondition
  dual : CompleteVarieties.NumberFieldDimCondition
  errCondition : ErrCondition_5 → NumberFieldBasisCondition_10

structure ComplementOneConditionOneCondition : Prop where
  complement : NumberFieldMvPolynomialCondition_6
  hcompHspan : ArithmeticCondition_55
  numDen_6 : MvPolynomialBoundedDegreeCondition_11
  equivOfBijective_5 : CharZeroGermCondition_6
  oneCondition : OneCondition
  oneCondition_2 : OneCondition_2
  hcoordSizeDim : LangConditionCondition_2
  injectiveBasisHsurjInjective : LangConditionCondition
  langCondition_11 : LangCondition_17
  unfoldHJdef : LangCondition_12
  subringLogMax : LangCondition_10
  sqrtBound_22 : TowerConditionCondition_3
  dsimpFinrank : TowerConditionCondition_4
  logHcard : TowerConditionTowerCondition
  unfoldLeSelfPow : TowerConditionTowerCondition_2

structure HlengthErrErrConditionAdjoinRange : Prop where
  hlengthErr : ErrCondition_4
  adjoinRange_3 : LangConditionCondition_3
  hcardToFinset : CharZeroAlgebraicIndependent
  langCondition_9 : LangCondition_18
  langCondition_5 : LangCondition_2
  langCondition_6 : LangCondition_14
  langCondition_7 : LangCondition_3
  placeNorm : LangErrCondition
  arithmeticPointIff : NumberFieldPointCondition_3
  errCondition_2 : ErrCondition_5
  errCondition_3 : ErrCondition_2
  hsizeIndependent : TowerConditionArithmeticCondition
  hbalancedTower : TowerConditionArithmeticCondition_2

theorem towerCondition_2 (t : BallEtaleSizedIteratesData) (k : BoundedParametersOneExtensionData) (s : ComplementOneConditionOneCondition) : TowerCondition_5 :=
  s.dsimpFinrank
    (s.unfoldHJdef k.minpoly t.reg t.extension t.mult t.adjoin
      (s.langCondition_11 k.bounded t.reg t.mult s.equivOfBijective_5
        (s.oneCondition k.arithmeticInProof_17 k.bounded k.parameters t.extension t.above)
        (s.injectiveBasisHsurjInjective t.reg t.extension t.mult s.numDen_6 s.equivOfBijective_5 t.lift t.basis
          (s.oneCondition_2 k.maximalIdealEqLog k.mvPolynomialIffEval t.ball))
        (s.hcoordSizeDim t.reg t.linear t.dependent)
        s.complement
        (s.hcompHspan k.maximalIdealEqLog)))
    (s.subringLogMax k.arithmeticInProof_17 k.bounded k.infinitePlaceMult k.quot k.tangent k.root) (s.sqrtBound_22 t.mult)

theorem rankFrames (t : BallEtaleSizedIteratesData) (k : BoundedParametersOneExtensionData) (s : ComplementOneConditionOneCondition) : TowerCondition :=
  ⟨s.logHcard t.reg t.extension t.above t.dependent (towerCondition_2 t k s), s.unfoldLeSelfPow k.bounded (towerCondition_2 t k s)⟩

theorem transferReg (t : BallEtaleSizedIteratesData) (k : BoundedParametersOneExtensionData) (k' : DualErrConditionExtensionData) (s : HlengthErrErrConditionAdjoinRange) (h : TowerCondition_5) :
    ArithmeticCondition_32 ∧ ArithmeticCondition_137 :=
  have transfer := s.langCondition_5 k'.maximalIdealEqLog t.reg t.kerEqIdeal
  have chartImpl := s.langCondition_6 k'.maximalIdealEqLog t.reg transfer
  have errCondition := k'.errCondition s.errCondition_2
  s.hbalancedTower
    (s.errCondition_3 k'.maximalIdealEqLog k'.dual t.reg s.arithmeticPointIff errCondition (s.adjoinRange_3 t.reg t.dependent) s.hcardToFinset
      (s.langCondition_9 t.reg t.linear) chartImpl (s.langCondition_7 k'.maximalIdealEqLog t.reg t.linear transfer)
      (s.placeNorm k'.maximalIdealEqLog k.arithmeticInProof_17 k.bounded k.root t.reg t.dependent transfer)
      (s.hlengthErr k'.maximalIdealEqLog t.reg t.linear t.dependent))
    h (s.hsizeIndependent k'.maximalIdealEqLog k'.dual s.arithmeticPointIff errCondition chartImpl)

end Arithmetic.V.SharpForm
