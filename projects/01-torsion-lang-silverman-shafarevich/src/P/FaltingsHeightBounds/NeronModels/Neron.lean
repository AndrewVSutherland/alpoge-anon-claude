module
public import P.FaltingsHeightBounds.NeronModels.IsLocalRingClosedPoint
public import P.FaltingsHeightBounds.NeronModels.ValuativeCriterionExistence2
public import P.FaltingsHeightBounds.NeronModels.LetIAlgebraMap

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron

public theorem neron_6 : IsNeronSubalgebraCondition :=
  IsNeronSubalgebraCondition.neron IsNeronSubalgebraCondition.isLocalRingClosedPoint IsNeronSubalgebraCondition.valuativeCriterionExistence_2
    (IsNeronSubalgebraCondition.toOverIsBasisAffineOpens IsNeronSubalgebraCondition.attachImage)

end Arithmetic.AbelianHeights.Neron
