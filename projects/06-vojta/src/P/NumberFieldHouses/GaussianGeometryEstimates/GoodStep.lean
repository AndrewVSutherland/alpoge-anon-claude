import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialBelowCondition
import P.NumberFieldHouses.GaussianGeometryEstimates.RelGrpOver
import P.NumberFieldHouses.GaussianGeometryEstimates.HyLeRfl

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory

namespace SupportMonomialSummableCondition
variable {A : SubmoduleMaskElimMaskData}

theorem convIdentity_3 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) (hz : BinaryForms.IsIntegerStepWithin z R)
    (i : ℤ) : relGrpOver_6 A ℓ y z R i =
      (convInProof R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (supportMonomialIff.2 hy).stepEqIcc one_pos (supportMonomialIff.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [relGrpOver_6, InrInlCondition_3.index, PrimesScalarColumnImageCondition.convIdentity, PrimesScalarColumnImageCondition.convEqIcc, h, NumberFieldFinrankCondition_10.conv]

end SupportMonomialSummableCondition

open SupportMonomialSummableCondition in
theorem goodStep (good : ConvIndexTheory.SubValuationConditionCondition) : SupportMonomialSummableCondition := by
  intro A y z R i xEqZero subringInProof_8 hy hz
  have hg := SubPrimesCondition.convValuationCondition good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨xEqZero.2 _, subringInProof_8.2 _⟩) i
  simp only [convIdentity_3 _ hy hz]
  exact ⟨hg.fin.comapAtTop, hg.fin.summableGtLog_4⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box

