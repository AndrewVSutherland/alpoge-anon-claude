import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.HabCard
import P.ClassFieldTheory.ExplicitFormulaBounds.LeOrGtFinrankLog

namespace DeductionImpl

open NumberField IsDedekindDomain

theorem leReflHabCard (H : OrderReductionHypotheses) : NumberFieldIsGaloisCondition_18 2 := by
  have h := VonMangoldtArithmeticFunctionTheory.leOrGtFinrankLog (le_refl (3 / 2 : ℝ))
    (VonMangoldtArithmeticFunctionTheory.habCard H.discrIdentity H.isDedekindDomainInProof H.subringEqOver H.order H.modulusInProof_2)
  norm_num at h
  exact h

end DeductionImpl
