import P.NumberFieldHouses.GaussianGeometryEstimates.SubConditionCondition
import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesIntegralIdentityCondition

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def relGrpOver_6 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ ((y ⊞₂ z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.grpOver ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def PrimesSupportMonomialCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    A.B.scalarColumnImage ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (relGrpOver_6 A ℓ y z R i).toReal

def SupportMonomialSummableCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y z : A.M.F) (R : ℕ) (i : ℤ), A.RangeStepCondition y → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    (∀ ℓ, relGrpOver_6 A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (relGrpOver_6 A ℓ y z R i).toReal

def SupportMonomialScalarColumnImage : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.RangeStepCondition y → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    PrimePadicValNatCondition (fun ℓ => A.B.scalarColumnImage ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R))

def PrimesSupportMonomialCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P)) (i : ℤ), A.RangeStepCondition y →
    A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    ∑ τ ∈ s, RealValuedLattice.rel ((A.resInProof ⟨P, τ⟩ (y ⊞₂ z)).step (i : ℝ)) ((A.resInProof ⟨P, τ⟩ y ⊞₂ A.resInProof ⟨P, τ⟩ z).step (i : ℝ)) ≤
      A.dim * (relGrpOver_6 A P y z R i).toReal

def PrimesSupportMonomialCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P)), A.RangeStepCondition y → A.RangeStepCondition z →
    BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂ L2Filtration.jointRankMeasure (A.resInProof ⟨P, τ⟩ (y ⊞₂ z)) (A.resInProof ⟨P, τ⟩ y ⊞₂ A.resInProof ⟨P, τ⟩ z) ≤
      A.dim * (2 * A.B.scalarColumnImage P y z)

def SupportMonomialBelowCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.RangeStepCondition y → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    A.BelowInProof (fun P => dist (A.resInProof P (y ⊞₂ z)) (A.resInProof P y ⊞₂ A.resInProof P z) ^ 2) (fun ℓ => 8 * R * A.B.scalarColumnImage ℓ y z) ∧
    A.BelowInProof (fun P => conePairing (A.resInProof P y) (A.resInProof P z) - conePairing y z) (fun ℓ => 4 * R * A.B.scalarColumnImage ℓ y z)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
