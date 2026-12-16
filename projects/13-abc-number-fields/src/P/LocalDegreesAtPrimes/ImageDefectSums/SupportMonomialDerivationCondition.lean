import P.NumberFieldHouses.GaussianGeometryEstimates.Below

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def LogPrimesLogCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.RangeStepCondition y → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    PrimePadicValNatCondition (fun ℓ => A.B.scalarColumnImage ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R)) ∧
    A.BelowInProof (fun P => dist (A.resInProof P (y ⊞₂ z)) (A.resInProof P y ⊞₂ A.resInProof P z) ^ 2)
        (fun ℓ => 8 * R * A.B.scalarColumnImage ℓ y z) ∧
    A.BelowInProof (fun P => conePairing (A.resInProof P y) (A.resInProof P z) - conePairing y z) (fun ℓ => 4 * R * A.B.scalarColumnImage ℓ y z)

def SubBelowCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (U U' : A.M.Sub Unit), A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    PrimePadicValNatCondition (fun ℓ => A.B.relGrpOver_2 ℓ U U') (4 - A.asIdealEqP U - A.asIdealEqP U') ∧
    A.asIdealEqP U + A.asIdealEqP U' - 4 ≤ A.asIdealEqP (U ⊔ U') ∧ A.asIdealEqP U + A.asIdealEqP U' - 4 ≤ A.asIdealEqP (U ⊓ U') ∧
    A.BelowInProof (fun P => RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊔ U')) (A.polynomialIdentity P U ⊔ A.polynomialIdentity P U'))
        (fun ℓ => A.B.relGrpOver_2 ℓ U U') ∧
    A.BelowInProof (fun P => RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊓ U')) (A.polynomialIdentity P U ⊓ A.polynomialIdentity P U'))
        (fun ℓ => A.B.relGrpOver_2 ℓ U U')

def SupportMonomialStepCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y : A.M.F) (R : ℕ) (l : ℤ), A.RangeStepCondition y → BinaryForms.IsIntegerStepWithin y R → -A.asIdealEqP (y.step l) ≤ A.D y

def SupportMonomialDerivationCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y : A.A₀.M.F) (R : ℕ), A.A₀.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R → A.FamIsClosedIInterData R (A.d₀.D y) (A.B.derivationInProof_8 y)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
