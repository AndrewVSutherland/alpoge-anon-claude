import P.BombieriLangHeights.ExplicitTowerBounds.BirationalData
import P.BombieriLangHeights.DivisorialModels.SchemeSetting
import P.BombieriLangHeights.DivisorialModels.SupportCoeff
import P.BombieriLangHeights.DivisorialModels.EvalIdentityAeval
import P.BombieriLangHeights.DivisorialModels.HcompHdense
import P.BombieriLangHeights.DivisorialModels.Sublattice
import P.BombieriLangHeights.DivisorialModels.EqRatCastIsUnit
import P.BombieriLangHeights.DivisorialModels.LtIffLeAndNeOneLeValIff
import P.BombieriLangHeights.DivisorialModels.MvPolynomial
import P.BombieriLangHeights.DivisorialModels.NeZeroEqOrNe
import P.BombieriLangHeights.DivisorialModels.OptionEquivLeftAeval
import P.BombieriLangHeights.DivisorialModels.UpdateIdentity
import P.BombieriLangHeights.IdealSheafHeights.HunitNotLt
import P.BombieriLangHeights.IdealSheafHeights.LiftCondition
import P.BombieriLangHeights.IdealSheafHeights.Derivation
import P.BombieriLangHeights.IdealSheafHeights.AlgebraMapResidueField
import P.BombieriLangHeights.IdealSheafHeights.CharZeroValuationSubringCondition24Inclusion
import P.BombieriLangHeights.IdealSheafHeights.GCondition
import P.EffectiveVojtaInequality.SizeArithmetic.Matrix
import P.EffectiveVojtaInequality.SizeArithmetic.EraseFinsupp
import P.EffectiveVojtaInequality.SizeArithmetic.InjectiveEqAlgebraMap
import P.EffectiveVojtaInequality.SizeArithmetic.CardMatrix
import P.EffectiveVojtaInequality.SizeArithmetic.OptionEquivLeftHPdef
import P.EffectiveVojtaInequality.FunctionFieldDerivations.Derivation
import P.BombieriLangHeights.GeneralTypeModels.OfAlgebraMapEqSubsingleton
import P.BombieriLangHeights.GeneralTypeModels.BasisDualBasis
import P.BombieriLangHeights.GeneralTypeModels.LinearEquivOfBijective
import P.EffectiveVojtaInequality.UltrafilterFrames.FinrankIdentityFinitePlace
import P.EffectiveVojtaInequality.UltrafilterFrames.SimpleMatrix
import P.EffectiveVojtaInequality.UltrafilterFrames.ValuationMapMul
import P.EffectiveVojtaInequality.UltrafilterFrames.FormallyEtaleAlgebraicClosure
import P.EffectiveVojtaInequality.UltrafilterFrames.DerivationEqn
import P.EffectiveVojtaInequality.UltrafilterFrames.StrictValuation
import P.VojtaSharpForm.GermDepthBounds.AdjoinRange

namespace Arithmetic.TowerFactorials
open AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.V.SharpForm Arithmetic.CompleteVarieties

theorem compactnessRegSpecialise : DomIntegralIdentityFinFaceData where
  sizes := DivisorialModels.schemeSetting_4
  langInProof_4 := DivisorialModels.factorialVars
  fraction := DivisorialModels.evalIdentityAeval
  cardIffValuationIdentity := DivisorialModels.hcompHdense
  descend := DivisorialModels.sizeBoundDownMap
  langInProof_3 := DivisorialModels.eqRatCastIsUnit
  formallyUnramifiedLocalization := DivisorialModels.neZeroEqOrNe DivisorialModels.schemeSetting_4 DivisorialModels.evalIdentityAeval DivisorialModels.hcompHdense
    (DivisorialModels.hliftHO (SpaceAnalyticAtCondition.simpleMatrix SpaceAnalyticAtCondition.strictValuation SpaceAnalyticAtCondition.valuationMapMul SpaceAnalyticAtCondition.derivationEqn)
      SpaceAnalyticAtCondition.formallyEtaleAlgebraicClosure) DivisorialModels.topInjMap
  langInProof_5 := DivisorialModels.optionEquivLeftAeval
  langInProof_2 := DivisorialModels.updateIdentity_6
  hTrueGt := CharZeroIntermediateFieldCondition_4.imageIntermediateField (CharZeroIntermediateFieldCondition_4.liftCondition_71 DerivationCharZeroTheory.injectiveAeval CharZeroIntermediateFieldCondition_4.hunitNotLt_2)
  langInProof := IdealSheafHeights.gCondition DerivationCharZeroTheory.injectiveAeval CharZeroIntermediateFieldCondition_4.hunitNotLt_2 IdealSheafHeights.comapAlgebraMap_4
  base := IdealSheafHeights.algebraMapResidueField
  closure := SpaceAnalyticAtCondition.formallyEtaleAlgebraicClosure
  maximalIdealEqLog := basisAdjoinRange.maximalIdealEqLog
  count := PairForm.finrankIdentityFinitePlace
  trdeg := ofAlgebraMapEqSubsingleton
  basis := basisDualBasis
  evaluation := linearEquivOfBijective
  basic := SizeCalculus.hnoneInProof
  monic := SizeCalculus.optionEquivLeftHPdef
  charpoly := SizeCalculus.cardMatrix_3
  langInProof_8 := SizeCalculus.polynomialMvPolynomial_47
  langInProof_7 := SizeCalculus.mapZeroBoundedDegree
  arithmeticInProof := boundedParameters.arithmeticInProof_17
  root := boundedParameters.root 0 _ _ ⟨(boundedParameters.arithmeticInProof_17 0).1, fun _ => le_rfl⟩
  height := boundedParameters.quot 0 _ _ ⟨(boundedParameters.arithmeticInProof_17 0).1, fun _ => le_rfl⟩
  sized := hGGIndepHspanHsize.sized
  reg := hGGIndepHspanHsize.reg
  regular := adjoinRange_3 hGGIndepHspanHsize.reg hGGIndepHspanHsize.dependent
  transfer := langCondition_5 basisAdjoinRange.maximalIdealEqLog hGGIndepHspanHsize.reg hGGIndepHspanHsize.kerEqIdeal

theorem towerGt_2 : NumberFieldGermCondition_3 (fun n β d => towerInProof (n + d) β) fun n β d L => L + towerInProof (n + d) β :=
  hlengthErr basisAdjoinRange.maximalIdealEqLog hGGIndepHspanHsize.reg hGGIndepHspanHsize.linear hGGIndepHspanHsize.dependent _ _ towerCondition_5

end Arithmetic.TowerFactorials
