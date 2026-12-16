module
public import P.SmallPlaneModels.WittVectorCoeffs.IooSumCongr
public import P.SmallPlaneModels.WittVectorCoeffs.LogCondition
public import P.SmallPlaneModels.WittVectorCoeffs.LevelCondition
public import P.SmallPlaneModels.WittVectorCoeffs.LamHkHkExp
public import P.SmallPlaneModels.WittVectorCoeffs.CoeffWittVector
public import P.SmallPlaneModels.WittVectorCoeffs.HbasicHmono
public import P.SmallPlaneModels.WittVectorCoeffs.NilZeroMem
public import P.SmallPlaneModels.WittVectorCoeffs.CastPosNe
public import P.SmallPlaneModels.WittVectorCoeffs.HsymmMvPolynomial
public import P.SmallPlaneModels.WittVectorCoeffs.MonotoneCondition
public import P.SmallPlaneModels.WittVectorCoeffs.HbaseKey
public import P.SmallPlaneModels.WittVectorCoeffs.AddCoeffPeval
public import P.SmallPlaneModels.WittVectorCoeffs.CoeffHsymm
public import P.SmallPlaneModels.WittVectorCoeffs.OutPrime
public import P.SmallPlaneModels.WittVectorCoeffs.InfinitePlaceUniv
public import P.SmallPlaneModels.WittVectorCoeffs.CoeffIdentityLeOneIffEqZeroOrEqOne
public import P.SmallPlaneModels.WittVectorCoeffs.MkMemProductHl
public import P.SmallPlaneModels.WittVectorCoeffs.InjectiveCondition
public import P.SmallPlaneModels.WittVectorCoeffs.AevalTranscendental
public import P.SmallPlaneModels.WittVectorCoeffs.HconstNil
public import P.SmallPlaneModels.WittVectorCoeffs.HRFinitePlace
public import P.SmallPlaneModels.WittVectorCoeffs.ResAlgebraMap
public import P.SmallPlaneModels.WittVectorCoeffs.Arithmetic
public import P.SmallPlaneModels.WittVectorCoeffs.HbasicHprod

@[expose] public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial

theorem evalIdentity_174 : PrimeDepCondition_15 := iooSumCongr

theorem evalIdentity_346 : PrimeDepCondition_2 := hsymmMvPolynomial evalIdentity_174

theorem evalIdentity_304 : PrimeWittVectorCondition_35 := addCoeffPeval evalIdentity_174

theorem evalIdentity_507 : PrimeWittVectorCondition_37 := coeffHsymm evalIdentity_346 evalIdentity_304

theorem evalIdentity_224 : PrimeCharPCondition_140 := coeffWittVector evalIdentity_304

theorem levelCondition_5 : LevelCondition_2 := levelCondition_2

theorem monotoneCondition_5 : MonotoneCondition_4 := monotoneCondition

theorem levelCondition_4 : LevelNatDegreeCondition := coeffIdentityLeOneIffEqZeroOrEqOne levelCondition_5

theorem hbasicHmonoMonotoneCondition : CardLevelCondition := hbasicHmono monotoneCondition_5 levelCondition_4

theorem levelConditionMonotoneCondition : PrimeCharPCondition_159 :=
  outPrime_35 levelCondition_5 monotoneCondition_5 levelCondition_4

theorem hbaseKey_2 : LevelSingleCondition := hbaseKey

theorem levelCondition_3 : LevelCondition_3 := nilZeroMem levelCondition_4

theorem cardInProof_115 : AbsoluteValueInjectiveCondition := cardInProof_86

theorem arithmeticInProof_265 : AbsoluteValueInfinitePlaceCondition := infinitePlaceUniv

theorem injectiveCondition_3 : InjectiveCondition_5 := injectiveCondition

theorem arithmeticInProof_319 : NumberFieldInfinitePlaceCondition_28 := castPosNe

theorem logCondition_16 : LogCondition_14 := logCondition_13

theorem arithmeticCondition_142 : ArithmeticCondition_155 := lamHkHkExp

theorem leRflCard : AbsoluteValueInjectiveCondition_3 := by
  intro ι _ _ L _ v a ha hna i
  refine arithmeticInProof_265 ι L v a 1 1 ha le_rfl ((cardInProof_115 ι L v a ha).2 hna) (fun x y h => ?_) i
  rw [one_mul] at h ⊢
  exact (hna x y).trans (max_le le_rfl h)

theorem cardAddLe : AbsoluteValueInjectiveCondition_2 := by
  intro ι _ _ L _ v a ha i
  refine arithmeticInProof_265 ι L v a (Fintype.card ι) (Fintype.card ι + 1) ha (by linarith)
    (cardInProof_115 ι L v a ha).1 (fun x y h => ?_) i
  calc v (x + y) ≤ v x + v y := v.add_le x y
    _ ≤ (Fintype.card ι + 1) * v x := by linarith

theorem arithmeticInProof_183 : NumberFieldFinitePlaceCondition_27 := hRFinitePlace

theorem arithmeticInProof_335 : AlgebraMapProdCondition := arithmeticInProof_254

theorem aevalCondition_7 : AevalCondition_14 := hconstNil arithmeticInProof_335

theorem aevalCondition_10 : EvalAevalCondition := aevalTranscendental aevalCondition_7

theorem arithmeticInProof_332 : ResInjOnCondition := resAlgebraMap

theorem evalIdentityLevelCondition : PrimeCharPCondition_143 :=
  hbasicHprod evalIdentity_346 evalIdentity_304 evalIdentity_507 levelCondition_5 monotoneCondition_5
    levelCondition_4 hbasicHmonoMonotoneCondition levelConditionMonotoneCondition levelCondition_3 aevalCondition_10
    arithmeticInProof_332 injectiveCondition_3

def LevelSubmoduleMonoLevelData.starRingEndEqPadicAlgCl {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : LevelSubmoduleMonoLevelData k A) : LevelSubmoduleMonoLevelData k A[X] where
  level := submoduleInProof_121 F
  mono := (monotoneCondition_5 k A F).1
  one_mem := (monotoneCondition_5 k A F).2.1
  mul_mem {m n a b} ha hb := (monotoneCondition_5 k A F).2.2 m n a b ha hb

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
