import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.CardMembershipAlg
import P.EllipticTranscendence.UnlikelyIntersections.Derivation3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.ArithmeticCondition_6

theorem cardMembership : SubmoduleMatrixFrameData := genSubmoduleLift C.posCountableMap
theorem cardMembership_41 : IdealMvPolynomialCondition_13 := (cardMembershipAlg_2 cardMembership).1
theorem cardMembership_29 : submoduleBinaryPolynomial := (cardMembershipAlg_2 cardMembership).2.1
theorem cardMembership_30 : IntermediateFieldIntermediateField := (cardMembershipAlg_2 cardMembership).2.2

end ModularOptimalSubvarieties.ArithmeticCondition_6
