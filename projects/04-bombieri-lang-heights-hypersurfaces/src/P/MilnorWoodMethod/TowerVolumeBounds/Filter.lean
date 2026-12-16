import P.MilnorWoodMethod.TowerVolumeBounds.CoreLogBound
import P.MilnorWoodMethod.TowerVolumeBounds.AlgebraicClosureIdealMap
import P.MilnorWoodMethod.TowerVolumeBounds.InfiniteGtMvPolynomial
import P.MilnorWoodMethod.TowerVolumeBounds.ElimMvPolynomial
import P.MilnorWoodMethod.TowerVolumeBounds.SingleIdentityTopIdentity
import P.MilnorWoodMethod.TowerVolumeBounds.Comp
import P.MilnorWoodMethod.TowerVolumeBounds.HbelowHUV
import P.MilnorWoodMethod.TowerVolumeBounds.BGtTaylor
import P.MilnorWoodMethod.TowerVolumeBounds.IsCoveringMapOnToIsEvenlyCovered
import P.MilnorWoodMethod.TowerVolumeBounds.Hroots
import P.MilnorWoodMethod.TowerVolumeBounds.SubmoduleMvPolynomial
import P.MilnorWoodMethod.TowerVolumeBounds.HnormPull
import P.MilnorWoodMethod.TowerVolumeBounds.FderivIdentity
import P.MilnorWoodMethod.TowerVolumeBounds.MvPolynomialEval
import P.MilnorWoodMethod.TowerVolumeBounds.HmapsIsCoveringMapOn
import P.MilnorWoodMethod.TowerVolumeBounds.SubmoduleSubsetSpan
import P.MilnorWoodMethod.TowerVolumeBounds.BGtHbound
import P.MilnorWoodMethod.TowerVolumeBounds.HspanImage
import P.MilnorWoodMethod.TowerVolumeBounds.Space
import P.MilnorWoodMethod.TowerVolumeBounds.IsoCastGt
import P.MilnorWoodMethod.TowerVolumeBounds.Hcover
import P.MilnorWoodMethod.TowerVolumeBounds.FderivIdentityMvPolynomial
import P.MilnorWoodMethod.TowerVolumeBounds.BetweenHdata
import P.MilnorWoodMethod.TowerVolumeBounds.HcoverAdmHbase
import P.MilnorWoodMethod.TowerVolumeBounds.HpreimageSubCompletionIdentity

namespace Arithmetic.MilnorWood.Core

theorem filterInProof_2 : BirationalData where
  hclosedIntermediateField := infiniteGtMvPolynomial
  primaryInProof_6 := isCoveringMapOnToIsEvenlyCovered
  primaryInProof_4 := submoduleMvPolynomial_16
  primaryInProof_3 := hpreimageSubCompletionIdentity
  taylor := fderivIdentityMvPolynomial
  normalFormInProof_5 := bGtTaylor
  primaryInProof_8 := mvPolynomialEval_33
  coreCondition_38 := elimMvPolynomial_4
  primaryInProof_7 := hmapsIsCoveringMapOn
  uncovered := hcoverAdmHbase
  framesInProof_3 := hnormPull
  primary := hspanImage
  primaryInProof_5 := fderivIdentity_53
  primaryInProof := isoCastGt
  diamondInProof_14 := submoduleSubsetSpan_2
  diamondInProof_12 := bGtHbound
  diamondInProof_13 := spaceInProof_4
  star := hcoverInProof_2
  components := algebraicClosureIdealMap
  deep := bGtCore
  primaryInProof_2 := singleIdentityTopIdentity
  charZeroCharZeroOfInjectiveAlgebra_2 := hrootsInProof
  between := coreLogBound
  diamondInProof_9 := hbelowHUV
  coreFilter := betweenHdata

end Arithmetic.MilnorWood.Core
