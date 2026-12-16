import Mathlib
import P.EllipticTranscendence.PeriodLattices.Hcomap
import P.EllipticTranscendence.PeriodLattices.MvPolynomial2
import P.EllipticTranscendence.PeriodLattices.RangeStepCondition
import P.EllipticTranscendence.PeriodLattices.BiUnionSupport
import P.EllipticTranscendence.PeriodLattices.AddGt4
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C

theorem addGtHyNPos (minpolyInProof_6 : IsAlgClosedIdealCondition) (hL : AlgebraicIndependentIsAlgebraic_3) : SubringPullCondition :=
  minpolyInProof_3 finBasisUniv arootsInProof JInvariantUnlikelyIntersections.G.addGt_6 JInvariantUnlikelyIntersections.J.hyNPos minpolyInProof_6 hL isNoetherianNoetherian_3

theorem hyNPos_13 (minpolyInProof_6 : IsAlgClosedIdealCondition) (hL : AlgebraicIndependentIsAlgebraic_3) : MinpolyCondition :=
  hyNPos_10 (addGtHyNPos minpolyInProof_6 hL)

theorem hyNPos_11 (minpolyInProof_6 : IsAlgClosedIdealCondition) (hL : AlgebraicIndependentIsAlgebraic_3) : JInvariantUnlikelyIntersections.subringMvPolynomial_4 :=
  hyNPos_13 minpolyInProof_6 hL

end JInvariantUnlikelyIntersections.C
