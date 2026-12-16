import P.FaltingsHeightBounds.NeronModels.RelationsSmooth
import P.FaltingsHeightBounds.NeronModels.Neron
import P.FaltingsHeightBounds.NeronModels.ValuativeCriterionExistence
import P.FaltingsHeightBounds.NeronModels.ValuationSubring
import P.FaltingsHeightBounds.GoodReduction.HindepHspan2
import P.FaltingsHeightBounds.SmoothPlaceValuations.Submodule2
import P.FaltingsHeightBounds.NeronModels.NeronSmoothSmooth
import P.FaltingsHeightBounds.NeronModels.LogCondition
import P.FaltingsHeightBounds.NeronModels.AckGtHaveI
import P.BombieriLangHeights.HeightTransferSites.PlaceSubalgebraHaveIFree
import P.FaltingsHeightBounds.TopFormNormBounds.MulPosHmult
import P.FaltingsHeightBounds.NeronModels.HdownHmult
import P.FaltingsHeightBounds.GaussValuationExtensions.HaveIOfAlgebraMapEq
import P.FaltingsHeightBounds.NeronModels.ProCondition
import P.FaltingsHeightBounds.NeronModels.Neron3
import P.FaltingsHeightBounds.GoodReduction.IntermediateField
import P.FaltingsHeightBounds.NeronModels.LocalRingToSubring
import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeights

namespace Arithmetic.AckermannBounds.AckWithReducibleTheory_2
open Arithmetic.AbelianHeights.Neron

theorem properLocalRing : BirationalData where
  heightConjectureIffRoot_3 := neron_6
  proper := valuativeCriterionExistence
  localRingImpl := neronSmoothSmooth
  maximalIdealEqLog := placeSubalgebraHaveIFree
  ackGt := localRingToSubring
  up := hindepHspan
  formallyUnramifiedLocalization := valuationSubringInProof_21
  powDvdIdeal := proCondition
  taylor := neron_2
  powEqOne_4 := arithmeticAbelianHeights_140
  relationsInProof_2 := intermediateFieldInProof_54
  degree := hmultHy
  down := haveIOfAlgebraMapEq
  inlDerivative := logCondition_22
  theta := mulPosHmult
  smooth := hdownHmult
  top := ackGtHaveI

end Arithmetic.AckermannBounds.AckWithReducibleTheory_2
