import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.LiftSmoothHypersurfaces
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.Conj
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.CenterInvariant
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.SmoothHypersurfaces
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MvPolynomialIsHomogeneous
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.OfFiniteDetLog
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.HconvEvalIdentityMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.FinSubsetIUnionMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.DenomRootSetMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.Bound2
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.GenHaveIMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.LiftIsAlgClosureMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.SmoothHypersurfaces2
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.ConCharZeroMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.SmoothSmoothBijContDiffOnData
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.ExistsMaxValuationMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.FinInjMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.EqEmptyOrNonemptySubsetRflMap
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.Gen
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.AwayLocalization
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.AckMembershipStarIdentityMap

namespace SmoothHypersurfaces

theorem monodromyGeneration : MonodromyEvalConditionGenerationData where
  ratFunc_51 := liftSmoothHypersurfaces
  hull := intermediateFieldAdjoinMap
  hMap_222 := charZeroAlgebraRatMap
  ratFunc_67 := smoothHypersurfaces_43
  finsuppEqAdd := valuationIdentityRange
  ratFunc_66 := ofFiniteDetLog
  hMap_168 := hconvEvalIdentityMap
  monodromy := finSubsetIUnionMap
  generation := denomRootSetMap
  ratFunc_62 := boundImp
  subgroupInProof_28 := genHaveIMap
  constants := liftIsAlgClosureMap
  irrational := smoothHypersurfaces_40
  hMap_177 := conCharZeroMap
  smoothHypersurfaces_7 := intermediateFieldInductionOnAdjoin
  elimInProof_3 := existsMaxValuationMap
  isAlgClosedCharZero := finInjMap
  hMap_215 := eqEmptyOrNonemptySubsetRflMap
  generated := quantitativeInProof_14

theorem monodromyGenerationSmooth : CharZeroIntermediateFieldCondition_21 :=
  have h := monodromyGeneration.hull monodromyGeneration.ratFunc_51
  monodromyGeneration.smoothHypersurfaces_7 (monodromyGeneration.hMap_222 (ackMembershipStarIdentityMap smoothHypersurfaces_17) h) monodromyGeneration.ratFunc_67 (monodromyGeneration.hMap_177 h
    (monodromyGeneration.subgroupInProof_28 h (monodromyGeneration.generation (monodromyGeneration.monodromy monodromyGeneration.finsuppEqAdd (monodromyGeneration.hMap_168 monodromyGeneration.ratFunc_66)))
      monodromyGeneration.ratFunc_62) (monodromyGeneration.constants monodromyGeneration.ratFunc_51) monodromyGeneration.irrational)

end SmoothHypersurfaces
