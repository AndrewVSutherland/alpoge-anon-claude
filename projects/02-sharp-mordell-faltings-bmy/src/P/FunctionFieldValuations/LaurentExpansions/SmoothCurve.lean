import P.FunctionFieldValuations.UltraproductFunctionFields.SmoothCurve
import P.FunctionFieldValuations.LaurentExpansions.Szpiro
import P.FunctionFieldValuations.LaurentExpansions.DistIdentityMapPow
import P.FunctionFieldValuations.LaurentExpansions.InjValuationSubring
import P.FunctionFieldValuations.LaurentExpansions.TransitionMap
import P.FunctionFieldValuations.LaurentExpansions.PowBoundCardGt
import P.FunctionFieldValuations.LaurentExpansions.ValuationSubringPowBound
import P.FunctionFieldValuations.LaurentExpansions.LogExp
import P.FunctionFieldValuations.LaurentExpansions.CoreSize
import P.FunctionFieldValuations.LaurentExpansions.Count
import P.FunctionFieldValuations.LaurentExpansions.AevalEqAlgebraMap
import P.FunctionFieldValuations.LaurentExpansions.LogCho
import P.FunctionFieldValuations.LaurentExpansions.OrdGood
import P.FunctionFieldValuations.LaurentExpansions.HahnSeriesOrderSingle
import P.FunctionFieldValuations.LaurentExpansions.MemSpanOfIInfKerLeKerEqSelfOrEqSuccAbove
import P.FunctionFieldValuations.LaurentExpansions.FactorialBoundOff
import P.FunctionFieldValuations.LaurentExpansions.ResidualByPow
import P.FunctionFieldValuations.LaurentExpansions.ZMembershipEqOrNe
import P.FunctionFieldValuations.LaurentExpansions.FinFiniteIcc
import P.FunctionFieldValuations.LaurentExpansions.CoreTop
import P.FunctionFieldValuations.LaurentExpansions.ValuationSubringArbitrary
import P.FunctionFieldValuations.LaurentExpansions.UniformCondition
import P.FunctionFieldValuations.LaurentExpansions.Const
import P.FunctionFieldValuations.LaurentExpansions.LtOrGtOfNeInl
import P.FunctionFieldValuations.LaurentExpansions.FiniteOut
import P.FunctionFieldValuations.LaurentExpansions.BasicHuniq
import P.FunctionFieldValuations.LaurentExpansions.RegSurj
import P.FunctionFieldValuations.LaurentExpansions.QuantitativeGeneralPosition
import P.FunctionFieldValuations.LaurentExpansions.MapOneHahnSeries
import P.FunctionFieldValuations.LaurentExpansions.ProdGtDual
import P.FunctionFieldValuations.LaurentExpansions.TranscendentalIff
import P.FunctionFieldValuations.LaurentExpansions.ProdIdentity
import P.FunctionFieldValuations.LaurentExpansions.CastNeZeroNe
import P.FunctionFieldValuations.LaurentExpansions.Split2
import P.FunctionFieldValuations.LaurentExpansions.IsAlgebraicInsert
import P.FunctionFieldValuations.LaurentExpansions.System
import P.FunctionFieldValuations.LaurentExpansions.ValuationNeIff

namespace Arithmetic.FunctionFieldValuations

theorem smoothCurve (h : DescendProjectiveData) : SmoothCurve.DiscsOfWeil :=
  have c0 : SubringMapsCondition.ValuationData_7 := ⟨h⟩
  have c1 : SubringMapsCondition.ValuationDataValuationData_5 := ⟨c0, SubringMapsCondition.aIdentityHi c0⟩
  have c2 : SubringMapsCondition.ValuationData_8 := ⟨c1, SubringMapsCondition.posExistsNatOneDivLt c1⟩
  have c3Impl : SubringMapsCondition.ValuationDataValuationData_7 := ⟨c2, SubringMapsCondition.haHb_3 c2⟩
  have ofNatCond : SubringMapsCondition.ValuationData_5 := ⟨c3Impl, SubringMapsCondition.joinFilter c3Impl⟩
  have ofNatCond_2 : SubringMapsCondition.ValuationDataValuationData := ⟨ofNatCond, SubringMapsCondition.specMapPreimage ofNatCond⟩
  have dvdRflAlg : SubringMapsCondition.GeneralPositionValuationData := ⟨ofNatCond_2, SubringMapsCondition.genMembership_3 ofNatCond_2⟩
  have dvdRflMk : SubringMapsCondition.ValuationData := ⟨dvdRflAlg, SubringMapsCondition.reduceSize dvdRflAlg⟩
  have htFinrankBound : SubringMapsCondition.LogValuationData := ⟨dvdRflMk, SubringMapsCondition.valuationConditionAevalIdentity dvdRflMk⟩
  have mkHu : SubringMapsCondition.ValuationSubringData := ⟨htFinrankBound, SubringMapsCondition.placeScheme htFinrankBound⟩
  have valuePosOneNeZero : SubringMapsCondition.ValuationData_2 := ⟨mkHu, SubringMapsCondition.powBoundCardGt mkHu⟩
  have arithmeticConstantTuple_3 : SubringMapsCondition.ValuationDataValuationData_4 := ⟨valuePosOneNeZero, SubringMapsCondition.isAlgClosedOfExistsRoot valuePosOneNeZero⟩
  have hAddCommIdentity : SubringMapsCondition.DerivationConditionValuationData := ⟨arithmeticConstantTuple_3, SubringMapsCondition.surjInvValuationIff arithmeticConstantTuple_3⟩
  have hAddCommIdentity_2 : SubringMapsCondition.ValuationData_4 := ⟨hAddCommIdentity, SubringMapsCondition.locInProof_38 hAddCommIdentity⟩
  have hCardEqCardImageLe_5 : SubringMapsCondition.ValuationDataValuationData_3 := ⟨hAddCommIdentity_2, SubringMapsCondition.existsEtaleChartLoc hAddCommIdentity_2⟩
  have hImageEqCardImageLe : SubringMapsCondition.ValuationData_3 := ⟨hCardEqCardImageLe_5, SubringMapsCondition.transcendentalMinpoly hCardEqCardImageLe_5⟩
  have hCardEqCardUnionLe : SubringMapsCondition.ValuationDataValuationData_6 := ⟨hImageEqCardImageLe, SubringMapsCondition.locAlgebraMap hImageEqCardImageLe⟩
  have hValuationBoundIdentity_2 : SubringMapsCondition.ValuationSubringData_2 := ⟨hCardEqCardUnionLe, SubringMapsCondition.topLoc hCardEqCardUnionLe⟩
  have hValuationBoundEqCardUnionLe : SubringMapsCondition.BoundedDegreeValuationData := ⟨hValuationBoundIdentity_2, SubringMapsCondition.boundedDegree_43 hValuationBoundIdentity_2⟩
  have hValuationBoundEqCardUnionLe_2 : SubringMapsCondition.ValuationData_6 := ⟨hValuationBoundEqCardUnionLe, SubringMapsCondition.isAlgebraicTowerTop hValuationBoundEqCardUnionLe⟩
  have hValuationBoundEqCardImageLe : SubringMapsCondition.ValuationDataValuationData_2 := ⟨hValuationBoundEqCardUnionLe_2, SubringMapsCondition.locGen hValuationBoundEqCardUnionLe_2⟩
  have hCardEqCardImageLe_4 : SubringMapsCondition.ValuationSubringData_3 := ⟨hValuationBoundEqCardImageLe, SubringMapsCondition.distIdentity_96 hValuationBoundEqCardImageLe⟩
  have h0 : LaurentExpansions.ValuationSubringData_16 := ⟨hCardEqCardImageLe_4⟩
  have h1 : LaurentExpansions.ValuationSubringData_29 := ⟨h0, LaurentExpansions.leadShift h0⟩
  have h2 : LaurentExpansions.ValuationSubringData_23 := ⟨h1, LaurentExpansions.transcendentalIff_3 h1⟩
  have h3 : LaurentExpansions.ValuationSubringData_18 := ⟨h2, LaurentExpansions.prodGtDual h2⟩
  have h4 : LaurentExpansions.ValuationSubringData_8 := ⟨h3, LaurentExpansions.algebraMapIdentity_132 h3⟩
  have h5 : LaurentExpansions.ValuationSubringData_9 := ⟨h4, LaurentExpansions.ltOrGtOfNeInl h4⟩
  have h6Impl : LaurentExpansions.SystemValuationSubringData := ⟨h5, LaurentExpansions.systemInProof_7 h5⟩
  have h7 : LaurentExpansions.ValuationSubringData_5 := ⟨h6Impl, LaurentExpansions.logExp_7 h6Impl⟩
  have h8Impl : LaurentExpansions.ValuationSubringData_4 := ⟨h7, LaurentExpansions.basicHuniq h7⟩
  have h9Impl : LaurentExpansions.CountValuationSubringData := ⟨h8Impl, LaurentExpansions.countInProof_8 h8Impl⟩
  have h10Impl : LaurentExpansions.ValuationSubringData_12 := ⟨h9Impl, LaurentExpansions.valuationSubringPowBound h9Impl⟩
  have h11Impl : LaurentExpansions.ValuationSubringData_7 := ⟨h10Impl, LaurentExpansions.mapOneHahnSeries h10Impl⟩
  have h12 : LaurentExpansions.ValuationSubringData_28 := ⟨h11Impl, LaurentExpansions.zMembershipEqOrNe h11Impl⟩
  have h13 : LaurentExpansions.ValuationSubringData_21 := ⟨h12, LaurentExpansions.baseInProof_9 h12⟩
  have depCondition_6 : LaurentExpansions.ValuationSubringData_6 := ⟨h13, LaurentExpansions.factorialBoundOff h13⟩
  have depInProof_131 : LaurentExpansions.ForAllDataValuationSubringData := ⟨depCondition_6, LaurentExpansions.szpiro depCondition_6⟩
  have expInProof_148 : LaurentExpansions.ValuationSubringData_27 := ⟨depInProof_131, LaurentExpansions.injValuationSubring depInProof_131⟩
  have depInProof_132 : LaurentExpansions.ValuationSubringData := ⟨expInProof_148, LaurentExpansions.valuationNeIff expInProof_148⟩
  have memComplSingletonIff_4 : LaurentExpansions.ValuationSubringData_19 := ⟨depInProof_132, LaurentExpansions.powBoundCardGt depInProof_132⟩
  have memComplSingletonIff_6 : LaurentExpansions.ValuationSubringData_25 := ⟨memComplSingletonIff_4, LaurentExpansions.aevalEqAlgebraMap_15 memComplSingletonIff_4⟩
  have memComplSingletonIff : LaurentExpansions.CoreValuationSubringData := ⟨memComplSingletonIff_6, LaurentExpansions.coreSize memComplSingletonIff_6⟩
  have h21 : LaurentExpansions.ValuationSubringData_14 := ⟨memComplSingletonIff, LaurentExpansions.regSurj memComplSingletonIff⟩
  have memComplSingletonIff_2 : LaurentExpansions.ValuationSubringData_11 := ⟨h21, LaurentExpansions.valuationSubringArbitrary h21⟩
  have h23 : LaurentExpansions.ValuationSubringData_17 := ⟨memComplSingletonIff_2, LaurentExpansions.finFiniteIcc memComplSingletonIff_2⟩
  have zModCastHom_3 : LaurentExpansions.ValuationSubringData_2 := ⟨h23, LaurentExpansions.coreTop h23⟩
  have memComplSingletonIff_5 : LaurentExpansions.BoundedDegreeValuationSubringData := ⟨zModCastHom_3, LaurentExpansions.boundedDegree_43 zModCastHom_3⟩
  have memComplSingletonIff_7 : LaurentExpansions.ValuationSubringData_20 := ⟨memComplSingletonIff_5, LaurentExpansions.distIdentityMapPow memComplSingletonIff_5⟩
  have memComplSingletonIff_3 : LaurentExpansions.ValuationSubringData_24 := ⟨memComplSingletonIff_7, LaurentExpansions.isAlgebraicInsert memComplSingletonIff_7⟩
  have pointsInProof_14 : LaurentExpansions.ValuationSubringData_13 := ⟨memComplSingletonIff_3, LaurentExpansions.castNeZeroNe_3 memComplSingletonIff_3⟩
  have pointsInProof_17 : LaurentExpansions.PointsValuationSubringData := ⟨pointsInProof_14, LaurentExpansions.quantitativeGeneralPosition pointsInProof_14⟩
  have hPowBound_74 : LaurentExpansions.ValuationSubringData_22 := ⟨pointsInProof_17, LaurentExpansions.finiteOut pointsInProof_17⟩
  have h31 : LaurentExpansions.ValuationSubringData_26 := ⟨hPowBound_74, LaurentExpansions.logCho hPowBound_74⟩
  have h32 : LaurentExpansions.ValuationSubringData_15 := ⟨h31, LaurentExpansions.logInProof_88 h31⟩
  have famCondition_2 : LaurentExpansions.ValuationSubringData_10 := ⟨h32, LaurentExpansions.fieldToAlgebra_3 h32⟩
  have ltTransPolynomialIdentityLt : LaurentExpansions.UniformConditionValuationSubringData := ⟨famCondition_2, LaurentExpansions.uniformCondition_2 famCondition_2⟩
  have dualCondition_5 : LaurentExpansions.ValuationSubringData_3 := ⟨ltTransPolynomialIdentityLt, LaurentExpansions.existsIntermediateFieldCharZero ltTransPolynomialIdentityLt⟩
  LaurentExpansions.haveIAlgebraMap dualCondition_5

end Arithmetic.FunctionFieldValuations
