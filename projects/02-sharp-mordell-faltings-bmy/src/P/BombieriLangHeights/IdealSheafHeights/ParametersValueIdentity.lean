import P.VarietiesOverNumberFields.RegularFunctions.TopologicalSpaceCloseds
import P.BombieriLangHeights.IdealSheafHeights.ComapBaseGConditionAtlasData
import P.BombieriLangHeights.IdealSheafHeights.CharZeroValuationSubringCondition24Inclusion
import P.BombieriLangHeights.IdealSheafHeights.AlgebraMapResidueField
import P.BombieriLangHeights.IdealSheafHeights.GCondition
import P.BombieriLangHeights.IdealSheafHeights.HmultHi
import P.BombieriLangHeights.IdealSheafHeights.AffineBasicOpen
import P.BombieriLangHeights.IdealSheafHeights.SwapAbsurd
import P.BombieriLangHeights.IdealSheafHeights.DualPole
import P.BombieriLangHeights.IdealSheafHeights.HPdimTIndep
import P.BombieriLangHeights.IdealSheafHeights.EvalCexp
import P.BombieriLangHeights.IdealSheafHeights.FormHeight
import P.BombieriLangHeights.IdealSheafHeights.ExistsSubsetOfMemOpen
import P.BombieriLangHeights.IdealSheafHeights.EmptyElim
import P.BombieriLangHeights.IdealSheafHeights.SchemeIdealShe
import P.BombieriLangHeights.IdealSheafHeights.UnfoldDefsCondition
import P.BombieriLangHeights.ExplicitHeights.AbcStatementPairCondition
import P.BombieriLangHeights.IdealSheafHeights.LocalResolutionDataNeZero

namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open Arithmetic.V.SchemeSetting Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory

theorem comapBase : ComapBaseGConditionAtlasData where
  atlasInProof_3 := hOGermToFunctionField
  comap := comapAlgebraMap_4
  base := algebraMapResidueField
  langInProof := gCondition
  liftCondition_86 := hmultHi
  generators := schemeIdealSheafData_2
  arithmeticInProof_95 := swapAbsurd
  tagInProof_2 := dualPole
  atlasInProof := hPdimTIndep
  errGt := liftCondition_48
  atlasInProof_2 := formHeightInProof_2
  mvPolynomialLeCard := hmainSubmoduleSubfield

theorem localResolutionDataNeZero : ExplicitInequalitiesImpl :=
  explicitInequalities locInProof_2 AddAddOneLeAckFactorTheory.locInProof_2 CharZeroIntermediateFieldCondition_4.filterInProof_2 finiteDimensionalLeDegree comapBase goodHGArithmeticVariants hconstJumpBaseHG

theorem locComapBase_2 : NumberFieldIdealSheafDataCondition_3 := (atlasValueIdentity_2 locInProof_2 finiteDimensionalLeDegree comapBase CompleteVarieties.localResolutionDataNeZero localResolutionDataNeZero).1

theorem locComapBase_3 : NumberFieldIdealSheafDataCondition_9 :=
  (atlasValueIdentity_2 locInProof_2 finiteDimensionalLeDegree comapBase CompleteVarieties.localResolutionDataNeZero localResolutionDataNeZero).2.1

theorem locComapBase : NumberFieldIdealSheafDataCondition_5 := (atlasValueIdentity_2 locInProof_2 finiteDimensionalLeDegree comapBase CompleteVarieties.localResolutionDataNeZero localResolutionDataNeZero).2.2

theorem ackBound_18 (g : ℕ) : ackInProof g ≤ ack 17 (g + 5) := AddAddOneLeAckFactorTheory.jumpLeAck_4 3 g

theorem emptyElimAtlasLoc : NumberFieldIdealSheafDataCondition := emptyElim_3 finiteDimensionalLeDegree.maximalIdealEqLog atlasLoc arithmeticInProof_102 schemeIdealSheafData_2

theorem hsurjHIspanValueIdentity : NumberFieldIdealSheafDataCondition_18 :=
  schemeIdealShe hsurjHIspan valueIdentityAddSubgroup finiteDimensionalLeDegree.valueIdentity finiteDimensionalLeDegree.rank
    (finiteDimensionalLeDegree.arithmeticCondition_54 (finiteDimensionalLeDegree.localFrame finiteDimensionalLeDegree.weakInProof_7 finiteDimensionalLeDegree.weakInProof_12 finiteDimensionalLeDegree.weakInProof_10
      finiteDimensionalLeDegree.weakInProof_11 finiteDimensionalLeDegree.weakInProof_6) finiteDimensionalLeDegree.weakInProof_4 (finiteDimensionalLeDegree.arithmeticCondition_21 finiteDimensionalLeDegree.addSubgroupInProof_8)
      finiteDimensionalLeDegree.parameters finiteDimensionalLeDegree.rank locInProof_2.wedge)

theorem parametersValueIdentity : NumberFieldIdealSheafDataCondition_11 :=
  unfoldDefsCondition finiteDimensionalLeDegree.weakInProof_4 finiteDimensionalLeDegree.parameters finiteDimensionalLeDegree.valueIdentity
    (finiteDimensionalLeDegree.arithmeticCondition_21 finiteDimensionalLeDegree.addSubgroupInProof_8) locInProof_2.wedge finiteDimensionalLeDegree.weakInProof_6 finiteDimensionalLeDegree.rank schemeIdealSheafData_2

end Arithmetic.CompleteVarieties.IdealSheafHeights
