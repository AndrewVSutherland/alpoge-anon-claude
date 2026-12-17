import P.AbcPolynomialMethod.FieldCountingCorollaries.MalleUpperWith
import P.AbcPolynomialMethod.FieldCountingCorollaries.NumberFieldFinrankCondition
import P.AbcPolynomialMethod.FieldCountingCorollaries.NormalClosureAlgebraicClosure
import P.AbcPolynomialMethod.FieldCountingCorollaries.MvPolynomialValuation
import P.AbcPolynomialMethod.FieldCountingCorollaries.PushNot

section

namespace ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3
open CountingFields

theorem fieldCountAndTorsionBounds {C : ℕ → ℕ} (core : AtMostFinrankCondition C) :
    UnramifiedOutsideWith (lamIdentity_6 C) ∧ DiscriminantMultiplicityWith (lamIdentity_6 C) ∧
      NearlyLinearWith (lamIdentity_6 C) ∧ MalleUpperWith (lamIdentity_6 C) ∧
      ClassGroupTorsionWith (torsionBoundImpl (lamIdentity_6 C)) :=
  have h := unramifiedOutsideWithLamIdentity core
  ⟨h, discriminantMultiplicityWith h, nearlyLinearWith h, malleUpperWith
      (CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.normalClosureAlgebraicClosure CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.pushNotInProof_12
          CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.multisetEquivEquiv) h,
    classGroupTorsionWith (torsionBoundInProof_2 h)⟩

end ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3
