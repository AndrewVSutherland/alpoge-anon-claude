import P.TranscendenceValuations.SmoothHypersurfaceCharts.Local2
import P.TranscendenceValuations.SmoothHypersurfaceCharts.BlockTriangularProdFilter
import P.TranscendenceValuations.SmoothHypersurfaceCharts.LocFromCols
import P.TranscendenceValuations.SmoothHypersurfaceCharts.IsLUBRange
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SingleIdentityFderiv
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DotProductCommLine
import P.TranscendenceValuations.SmoothHypersurfaceCharts.MatrixDetMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.ScalarColumnImage
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SubtypeCodRestrictMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.MulProdEraseEraseSingle
import P.TranscendenceValuations.SmoothHypersurfaceCharts.Gen
import P.TranscendenceValuations.SmoothHypersurfaceCharts.Local
import P.TranscendenceValuations.SmoothHypersurfaceCharts.AlgebraicClosureAlgebraMapMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.Int
import P.TranscendenceValuations.SmoothHypersurfaceCharts.ValuationLeIffIsDiscreteValuationRing
import P.TranscendenceValuations.SmoothHypersurfaceCharts.CompElimSumAlgEquiv
import P.TranscendenceValuations.SmoothHypersurfaceCharts.IntegralClosureIsNoetherianRing
import P.TranscendenceValuations.SmoothHypersurfaceCharts.LinearPMapSmulLeSmulOfNonnegLeft
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SmoothHypersurfacesComapMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.CommutatorApplyMulLeOne
import P.TranscendenceValuations.SmoothHypersurfaceCharts.FinsumNegDistribFinsumCongr
import P.TranscendenceValuations.SmoothHypersurfaceCharts.IndCoeffIdentityMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.CharZeroCharZeroOfInjectiveAlgebra2
import P.TranscendenceValuations.SmoothHypersurfaceCharts.CharZeroCharZeroOfInjectiveAlgebra
import P.TranscendenceValuations.SmoothHypersurfaceCharts.EventuallyAllExistsFin
import P.TranscendenceValuations.SmoothHypersurfaceCharts.Count
import P.TranscendenceValuations.SmoothHypersurfaceCharts.LiftIsAlgClosureMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SubmonoidConditionMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SubMembershipElimMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SubmoduleValuationIffMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.TransitionMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.ProjectiveVarieties
import P.TranscendenceValuations.SmoothHypersurfaceCharts.TopIdentityUniformBoundsMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.CharZeroCharZeroOfInjectiveAlgebra3
import P.TranscendenceValuations.SmoothHypersurfaceCharts.TransitionMap2
import P.TranscendenceValuations.SmoothHypersurfaceCharts.TransitionMap3
import P.TranscendenceValuations.SmoothHypersurfaceCharts.RangeCoeffMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.TranscendentalAdjoinIffInvIff
import P.TranscendenceValuations.SmoothHypersurfaceCharts.Mono
import P.TranscendenceValuations.SmoothHypersurfaceCharts.TopProjectiveVarietiesMap
import P.TranscendenceValuations.SmoothHypersurfaceCharts.Iff
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SatAlgebraAdjoinLeAdjoin
import P.ShafarevichVarieties.RegularPluriforms.SmoothHypersurfacesExplicitBounds
import P.TranscendenceValuations.ResidueMaps.UniformBounds4
import P.TranscendenceValuations.DualDerivationBases.Submodule2
import P.TranscendenceValuations.SmoothHypersurfaceCharts.ExistsValuationSubringAlgebraMap
import P.TranscendenceValuations.DualDerivationBases.Submodule

open UniformBounds.Top

namespace ProjectiveVarieties.K

theorem locLocal_2 : LocLocalExtendTensorData where
  loc := localInProof_8
  tensorInProof_9 := wittVectorProdCongr
  localInProof_5 := localInProof_7
  tensorInProof_13 := isLUBRange
  extend := singleIdentityFderiv
  existsCard_2 := linearCombinationKey
  matrixInr := matrixDetMap
  sBound_15 := polynomialIdentityUniv
  hMap_234 := subtypeCodRestrictMap
  tensorInProof_11 := sumPosSupportNonempty
  invariant := singleMembershipMvPolynomialMap
  localInProof_4 := localInProof_6
  tensor := algebraicClosureAlgebraMapMap
  split := localInProof_3

theorem fieldsArithmetic_3 : FieldsAtlasGermToFrameData where
  fields := comapUniformBoundsMap
  arithmeticInProof_151 := trdegTrdegAddEqMap
  atlas := submonoidMapInProof
  hMap_65 := orIffNotImpLeftOutMap
  hMap_214 := smoothHypersurfacesComapMap
  germ := germInProof_4
  hkConstantCoeff := germInProof_2
  positive := indCoeffIdentityMap
  hMap_239 := charZeroCharZeroOfInjectiveAlgebra_23
  matrixNeZero := charZeroCharZeroOfInjectiveAlgebra_10
  hMap_25 := indAdjoinMap
  count := countInProof_14
  constants := liftIsAlgClosureMap
  restrict := submonoidConditionMap
  hMap_163 := subMembershipElimMap
  hMap_223 := submoduleValuationIffMap
  hMap_209 := pairIdentityCharZeroMap
  projectiveVarieties_13 := projectiveVarieties_41
  diagonal := topIdentityUniformBoundsMap
  contra := charZeroCharZeroOfInjectiveAlgebra_18
  fieldsArithmetic_2 := countInProof_12
  subringCondition_18 := subringCondition_20
  hformHchart := rangeCoeffMap
  mvPolynomialCardCarrier_4 := indAlgebraicIndependentMap
  hMap_195 := indBasMap
  toFrame := topProjectiveVarietiesMap

theorem locLocalSmoothHypersurfaces : SmoothHypersurfacesProjectiveData :=
  have o := B.resolveProjectiveVarieties
  ⟨locExtend locLocal_2, o.smoothHypersurfaces, o.intermediateFieldAlgebraicNumbers, o.smoothHypersurfaces_2, o.smoothHypersurfaces_6, SmoothHypersurfaces.domProjectiveVarieties.smoothHypersurfaces_8 (SmoothHypersurfaces.domProjectiveVarieties.desc o.smoothHypersurfaces), o.qMemAlgebraMap, o.projectiveVarieties_4, o.projectiveVarieties_5, o.differentiableAtGtTop, o.rings, o.projectiveVarieties_6,
    B.logSmoothHypersurfaces SmoothHypersurfaces.explicitBounds_15.logInProof_20 o.smoothHypersurfaces, uniformBounds_5, uniformBounds_15, uniformBounds_6, uniformBounds_11, uniformBounds_12, uniformBounds_8, uniformBounds_16, uniformBounds_13, uniformBounds_23, uniformBounds_17, uniformBounds_68, uniformBounds_30, uniformBounds_94, uniformBounds_115, uniformBounds_109,
    submoduleInProof_65.PrimeRenameIffIsoTheory.submoduleInProof_192 (submoduleInProof_65.LeOneIffLeOneIsEmptyIffIsAlgebraicTheory.submoduleInProof_301 uniformBounds_5 uniformBounds_6 uniformBounds_15 uniformBounds_11) uniformBounds_115 uniformBounds_94 submoduleInProof_65.ValueGroupZeroLtIffTheory.existsValuationSubringAlgebraMap⟩

theorem fieldsArithmetic : CharZeroAdjoinCondition_2 := (hyperbolicGtAck locLocalSmoothHypersurfaces fieldsArithmetic_3).2

theorem idealIdentity_51 : D.IdealIdentitySummandData :=
  have o := B.resolveProjectiveVarieties
  have b := B.domProjectiveVarieties
  have existsCastSubmatrix := b.effectiveInProof o
  ⟨o, b.effectiveInProof_6 o, b.summandInProof_3 o, existsCastSubmatrix, b.effectiveInProof_2 o, b.summandInProof_4 o existsCastSubmatrix (b.hMap_154 o existsCastSubmatrix (b.effectiveInProof_2 o)), b.idealIdentity_8 o,
    b.summandInProof o, b.summandInProof_2 o⟩

end ProjectiveVarieties.K

namespace ProjectiveVarieties.CompactnessTopTheory

theorem fieldsArithmetic_2 : AlgebraicClosureValuationSubring := K.topElimMap K.locLocalSmoothHypersurfaces (K.hyperbolicGtAck K.locLocalSmoothHypersurfaces K.fieldsArithmetic_3).1

theorem algebraMapIdentity : Base := K.baseInProof_3 K.idealIdentity_51 B.smoothHypersurfacesExplicitBounds K.fieldsArithmetic

end ProjectiveVarieties.CompactnessTopTheory
