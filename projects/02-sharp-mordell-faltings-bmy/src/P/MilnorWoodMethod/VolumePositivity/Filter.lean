import P.MilnorWoodMethod.VolumePositivity.MvPolynomialEval
import P.MilnorWoodMethod.VolumePositivity.BGtHV
import P.MilnorWoodMethod.VolumePositivity.ArithmeticPosAevalIdentity
import P.MilnorWoodMethod.VolumePositivity.PullFwdDiffIterEqSumShift
import P.MilnorWoodMethod.VolumePositivity.BGtCore
import P.MilnorWoodMethod.VolumePositivity.SubsingletonElimSucc
import P.MilnorWoodMethod.VolumePositivity.Arithmetic3
import P.MilnorWoodMethod.VolumePositivity.AlgebraMapImpMap
import P.MilnorWoodMethod.VolumePositivity.HdiffExistsDerivation
import P.MilnorWoodMethod.VolumePositivity.Derivation
import P.MilnorWoodMethod.VolumePositivity.HbelowHUV
import P.MilnorWoodMethod.VolumePositivity.SubmoduleSubsetSpan
import P.MilnorWoodMethod.VolumePositivity.Hroots
import P.MilnorWoodMethod.VolumePositivity.IndAdjoinMap
import P.MilnorWoodMethod.VolumePositivity.IsClosedIsClosedLe
import P.MilnorWoodMethod.VolumePositivity.HconnProj
import P.MilnorWoodMethod.VolumePositivity.BorelGerm
import P.MilnorWoodMethod.VolumePositivity.DiamondSubmodule
import P.MilnorWoodMethod.VolumePositivity.FderivIdentityInr
import P.MilnorWoodMethod.VolumePositivity.CoverSubmodule
import P.MilnorWoodMethod.VolumePositivity.SubmoduleSubsetSpan2
import P.MilnorWoodMethod.VolumePositivity.BGtHbound
import P.MilnorWoodMethod.VolumePositivity.DualCore
import P.MilnorWoodMethod.VolumePositivity.Space
import P.MilnorWoodMethod.VolumePositivity.BGtStar
import P.MilnorWoodMethod.VolumePositivity.SubmoduleSubsetSpan3
import P.MilnorWoodMethod.VolumePositivity.LogBoundFinrankBound
import P.MilnorWoodMethod.VolumePositivity.HmonoHcont
import P.MilnorWoodMethod.VolumePositivity.Hcover
import P.MilnorWoodMethod.VolumePositivity.LogBound
import P.MilnorWoodMethod.VolumePositivity.SubmoduleSmulMem
import P.MilnorWoodMethod.VolumePositivity.Arithmetic
import P.MilnorWoodMethod.VolumePositivity.LogBoundValueNonneg
import P.MilnorWoodMethod.VolumePositivity.SumIdentityLinearMap

namespace Arithmetic.MilnorWood.VolumePositivity

theorem filterInProof_2 : BirationalData where
  diamondInProof_16 := arithmeticInProof_202
  addSubOfLe := hmonoHcont
  diamondInProof_8 := isClosedIsClosedLe
  logBound_15 := mvPolynomialEval_29
  diamondInProof_3 := coverSubmodule
  diamondInProof_5 := arithmeticInProof_233
  diamondInProof := logBoundValueNonneg
  diamondInProof_4 := logBound_398
  common := bGtHV
  diamondInProof_10 := submoduleSmulMem
  hMap_25 := indAdjoinMap
  mulNePow := logBoundFinrankBound
  diamondInProof_6 := submoduleSubsetSpan_4
  evaluation := derivationInProof_22
  atTopInProof_6 := fderivIdentityInr
  isSchemeTheoreticallyDominantSpec := algebraMapImpMap
  diamondInProof_11 := submoduleSubsetSpan_3
  diamondInProof_2 := sumIdentityLinearMap
  dual := hdiffExistsDerivation
  diamond := subsingletonElimSucc
  lowerBound := diamondSubmodule
  diamondInProof_14 := submoduleSubsetSpan_2
  diamondInProof_12 := bGtHbound
  diamondInProof_13 := spaceInProof_4
  diamondInProof_7 := arithmeticPosAevalIdentity
  star := hcoverInProof_2
  algebraMapIdentity_95 := hconnProj
  diamondInProof_15 := bGtStar
  deep := bGtCore
  charZeroCharZeroOfInjectiveAlgebra_2 := hrootsInProof
  core := coreInProof_39
  diamondInProof_9 := hbelowHUV
  limit := borelGerm
  positivity := dualCore

end Arithmetic.MilnorWood.VolumePositivity
