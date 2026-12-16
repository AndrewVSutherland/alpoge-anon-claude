import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

theorem endCondition_2 (l1 : EndConditionCondition_12) (l2Impl : EndConditionCondition_7) (expLeNorm : EndConditionCondition_6) (logLeMul : IntegralPointsCondition) (addBound_3 : EndConditionCondition_10)
    (addLePow_2 : ArithmeticSuperellipticCondition) (powerSeriesCardLe : EndConditionCondition_2) (argumentInProof_5 : EndConditionCondition) : EndCondition :=
  have co := logLeMul l1 (l2Impl l1) expLeNorm
  argumentInProof_5 expLeNorm co (addBound_3 expLeNorm co) (powerSeriesCardLe l1 expLeNorm addLePow_2)

theorem flipCondition_7 (h1 : EndConditionCondition_5) (h2 : EndConditionCondition_4) (h3 : EndConditionCondition_3) (k1Impl : DerivationConditionCondition_4) (k2Impl : DerivationConditionCondition_5)
    (k3 : DerivationConditionCondition_3) (k4 : DerivationConditionEndCondition) (k5 : DerivationConditionEndCondition_2) (c : CardInjectiveSupportMonomialPrimes) : FrameDerivationCondition :=
  have lo := h3 c (h1 c) (h2 c)
  have flipCondition := k1Impl c (h1 c) lo
  k5 c (h1 c) (h2 c) flipCondition (k2Impl c (h1 c) (h2 c) lo flipCondition) (k3 c (h1 c) (h2 c) lo flipCondition) (k4 c (h1 c) lo flipCondition)

theorem valDual (l1 : EndConditionCondition_12) (l2Impl : EndConditionCondition_7) (expLeNorm : EndConditionCondition_6) (logLeMul : IntegralPointsCondition) (addBound_3 : EndConditionCondition_10)
    (addLePow_2 : ArithmeticSuperellipticCondition) (powerSeriesCardLe : EndConditionCondition_2) (argumentInProof_5 : EndConditionCondition) (dimInProof_3 : ArithmeticCondition_296) (h1 : EndConditionCondition_5) (h2 : EndConditionCondition_4)
    (h3 : EndConditionCondition_3) (h4 : EndConditionCondition_8) (h5 : EndConditionCondition_9) (h6Impl : ArithmeticCondition_297) (h7 : DerivationConditionCondition_2) (h8Impl : FilterConditionCondition)
    (h9Impl : DerivationConditionCondition) (k1Impl : DerivationConditionCondition_4) (k2Impl : DerivationConditionCondition_5) (k3 : DerivationConditionCondition_3) (k4 : DerivationConditionEndCondition) (k5 : DerivationConditionEndCondition_2)
    (s1 : EndConditionCondition_13) (s2 : EndConditionCondition_11) (s3Impl : EndConditionRedConditionCondition) (m1 : RedConditionCondition) (prodEqMul : RedConditionCondition_4) (maxLeMaxRightMap : GroundRedConditionCondition)
    (modelInProof : RedConditionCondition_2) (sizeInProof : ArithmeticCondition_117) (modelInProof_3 : ArithmeticCondition_219) (lieInProof_5 : ArithmeticCondition_312) (modelInProof_4 : RedConditionCondition_3) (modelInProof_5 : LamConditionCondition)
    (modelInProof_8 : RedConditionDerivationCondition) (hCardBound_3 : DerivationConditionRedCondition_2) (hAddLeC : DerivationConditionRedCondition) (g1 : DerivativeConditionCondition_3) (g2 : DerivativeConditionCondition_4) (continuousLinearMapInProof : DerivativeConditionCondition_2)
    (subgroupInProof_2 : DerivativeConditionCondition_5) (decayLog : DerivativeConditionCondition) (liftExistsNatGe : SchemeSettingIsCMConditionCondition) (impLieMem : ArithmeticConditionCondition_59) (c : CardInjectiveSupportMonomialPrimes) (a : NormValuationMeanVData)
    (m : SkelGaussSumVertexParData) (f : SubgroupCoreConditionCondition) (r : RangeBoundGenusCondition) (b : GenusConditionSubmoduleCondition) (n : GenusConditionEtaleCoordinates_2) (s : GenusConditionEtaleCoordinates) :
    FrameDerivationCondition ∧ DerivativeCondition ∧ GenusConditionDerivationCondition ∧ GenusConditionDeltaCondition :=
  have v := endCondition_2 l1 l2Impl expLeNorm logLeMul addBound_3 addLePow_2 powerSeriesCardLe argumentInProof_5
  have p := flipCondition_7 h1 h2 h3 k1Impl k2Impl k3 k4 k5 c
  have co := h1 c
  have la := h2 c
  have lo := h3 c co la
  have cs := h4 c co la lo
  have mapMulMulNeZeroEq := h6Impl c co lo
  have flipCondition := k1Impl c co lo
  have pderivGt := m1 c a m f
  have rc := prodEqMul c m f co pderivGt
  have fractionRingAlgebraMap := maxLeMaxRightMap c m f la pderivGt
  have ratFuncEqTop := modelInProof c m co lo pderivGt rc fractionRingAlgebraMap
  have ilImpl := lieInProof_5 c co la lo pderivGt rc ratFuncEqTop (sizeInProof a) (modelInProof_3 c m f r co la lo pderivGt rc)
  have lt := hCardBound_3 mapMulMulNeZeroEq (s3Impl c co la v (s1 cs) (s2 c m)) pderivGt ratFuncEqTop ilImpl (modelInProof_4 c m f r co pderivGt rc) (modelInProof_5 m f pderivGt)
    (modelInProof_8 c f co lo pderivGt rc fractionRingAlgebraMap ratFuncEqTop)
  ⟨p, g2 c a, continuousLinearMapInProof a n p (g2 c a) (hAddLeC c m f co lo flipCondition (k2Impl c co la lo flipCondition) pderivGt rc fractionRingAlgebraMap ratFuncEqTop ilImpl) (g1 c a m f b),
    impLieMem a s b (subgroupInProof_2 c a) (liftExistsNatGe c a m b la lo mapMulMulNeZeroEq (h8Impl c co la (h7 c co lo) (h5 c co la v cs)) (h9Impl c co dimInProof_3) lt
      (decayLog c (g2 c a)))⟩

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
