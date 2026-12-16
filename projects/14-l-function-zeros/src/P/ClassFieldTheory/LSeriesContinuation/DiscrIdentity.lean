import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.DifferentiableEqMul
import P.ClassFieldTheory.LSeriesContinuation.FractionalIdealIdentity
import P.ClassFieldTheory.LSeriesContinuation.DiscrIdentity2

namespace DeductionImpl

theorem discrIdentity : NumberFieldDifferentiableCondition_2 := fun K _ _ ↦ LSeriesContinuation.discrIdentity_5 K

end DeductionImpl
