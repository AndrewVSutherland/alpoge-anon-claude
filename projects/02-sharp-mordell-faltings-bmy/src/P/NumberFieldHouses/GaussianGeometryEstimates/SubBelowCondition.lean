import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialDerivationCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SubBelowCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (U U' : A.M.Sub Unit), A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    A.BelowInProof (fun P => RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊔ U')) (A.polynomialIdentity P U ⊔ A.polynomialIdentity P U')) (fun ℓ => A.B.relGrpOver_2 ℓ U U') ∧
    A.BelowInProof (fun P => RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊓ U')) (A.polynomialIdentity P U ⊓ A.polynomialIdentity P U')) (fun ℓ => A.B.relGrpOver_2 ℓ U U')

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
