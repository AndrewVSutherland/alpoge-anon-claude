import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialBelowCondition
import P.NumberFieldHouses.GaussianGeometryEstimates.RelGrpOver

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSupportMonomialCondition_3
variable {A : SubmoduleMaskElimMaskData}

theorem convIdentity_4 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : StepLogCondition y 1 R) (hz : StepLogCondition z 1 R) (i : ℤ) :
    (ConvIndexTheory.convInProof R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      relGrpOver_6 A ℓ y z R i := by
  have h := hy.stepEqIcc one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [ConvIndexTheory.InrInlCondition_3.index, ConvIndexTheory.PrimesScalarColumnImageCondition.convIdentity, ConvIndexTheory.PrimesScalarColumnImageCondition.convEqIcc, relGrpOver_6, h, NumberFieldFinrankCondition_10.conv]

end PrimesSupportMonomialCondition_3

theorem hyHz (cellInProof : ConvIndexTheory.PrimesScalarColumnImageCondition) : PrimesSupportMonomialCondition_3 := by
  intro A ℓ y z R hy hz
  have hy' : StepLogCondition y 1 R := supportMonomialIff.2 hy
  have hz' : StepLogCondition z 1 R := supportMonomialIff.2 hz
  rw [cellInProof A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [PrimesSupportMonomialCondition_3.convIdentity_4 ℓ hy' hz' i]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
