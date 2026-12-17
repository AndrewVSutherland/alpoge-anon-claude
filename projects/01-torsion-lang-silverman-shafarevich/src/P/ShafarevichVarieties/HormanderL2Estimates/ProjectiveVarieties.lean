import P.ShafarevichVarieties.HormanderL2Estimates.ToLexIdentity
import P.ShafarevichVarieties.AffinePatches.ValuationSubringMatrixCondition
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc2
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbcSmooth
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc4
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc3
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc5
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc6
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc7
import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc9
import P.ShafarevichVarieties.HormanderL2Estimates.StarIdentityFactorialBoundMap
import P.ShafarevichVarieties.PeriodMaps.ProjectiveVarietiesLemmas
import P.TranscendenceValuations.DerivativeValuationBounds.GeneralType

open Arithmetic.Hyperbolic

namespace ProjectiveVarieties

theorem resolveProjectiveVarieties_2 : ResolveQualitativeNaturalAbcData where
  resolve := qualitativeNaturalAbc_8
  projectiveVarieties_6 := qualitativeNaturalAbcSmooth
  qualitativeNaturalAbc_5 := qualitativeNaturalAbc_11
  qualitativeNaturalAbc_7 := qualitativeNaturalAbc_16
  qualitativeNaturalAbc_3 := qualitativeNaturalAbc_14
  qualitativeNaturalAbc_6 := qualitativeNaturalAbc_9
  arithmeticInProof_45 := qualitativeNaturalAbc_10
  qualitativeNaturalAbc_2 := qualitativeNaturalAbc_12
  qualitativeNaturalAbc_4 := qualitativeNaturalAbc
  hMap_152 := starIdentityFactorialBoundMap

theorem qualitativeNaturalAbc_13 : ExplicitBoundsAndL2Inputs :=
  have z := SmoothHypersurfaces.explicitBounds_15
  have s := filterInProof_2
  have psImpl := s.birationalInProof_8 z.birationalInProof_4
  have smImpl := s.arithmeticHyperbolic psImpl
  ⟨z, psImpl, s.birationalInProof_20, s.birationalInProof_14 z.birationalInProof_4 z.birationalInProof smImpl (s.birationalInProof_44 z.birationalInProof_4 (s.birationalInProof_30 z.birationalInProof_4
    (s.birationalInProof_19 z.birationalInProof_4 s.birationalInProof_37) (s.birationalInProof_16 z.birationalInProof smImpl))), s.existsElimMulComm z.birationalInProof_4,
    s.pointwise z.birationalInProof z.openPartialHomeomorphEqTarget, s.birationalInProof_6 z.birationalInProof z.openPartialHomeomorphEqTarget,
    SmoothHypersurfaces.framesData.submonoidCondition_2 z.openPartialHomeomorphEqTarget z.birationalInProof z.birationalInProof_2 z.birationalInProof_7 SmoothHypersurfaces.domProjectiveVarieties.smoothHypersurfaces⟩

theorem uniformBoundsTop : UniformBoundsValuationIffUniformData :=
  ⟨UniformBounds.Top.uniformBounds_5, UniformBounds.Top.uniformBounds_15, UniformBounds.Top.uniformBounds_6, UniformBounds.Top.uniformBounds_11, UniformBounds.Top.uniformBounds_12, UniformBounds.Top.uniformBounds_24,
    UniformBounds.Top.uniformBounds_8, UniformBounds.Top.uniformBounds_16, UniformBounds.Top.uniformBounds_47, UniformBounds.Top.uniformBounds_77, UniformBounds.Top.uniformBoundsSubmodule⟩

theorem idealSheafData_3 : CharZeroValuationSubringCondition_4 ∧ CharZeroIdealCondition_5 := ringsPatchesResolve toLexIdentity uniformBoundsTop valuationSubringMatrixCondition hvImpl qualitativeNaturalAbc_13 resolveProjectiveVarieties_2

theorem projectiveVarieties_14 : CharZeroIdealCondition_5 := idealSheafData_3.2

end ProjectiveVarieties
