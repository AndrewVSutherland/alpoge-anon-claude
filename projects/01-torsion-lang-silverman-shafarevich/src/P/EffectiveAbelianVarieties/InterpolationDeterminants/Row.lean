import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.DirectSumHomogeneousSubmoduleOnePow
set_option autoImplicit false

theorem CanonicalHeights.P.row (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (matrixInProof_125 : CanonicalHeights.MvPolynomialCardCondition_18) : CanonicalHeights.FiniteDimensionalFinrankCondition_3 := fun _ _ _ _ _ _ _ _ _ _ _ _ m =>
  m.tor.exact.elim fun L h ν a b hb => CanonicalHeights.P.ElimRowCondition.sMemEval canonicalHeights_6 matrixInProof_125 (m.ext L h) m.cut m.le.1 ν a b hb
