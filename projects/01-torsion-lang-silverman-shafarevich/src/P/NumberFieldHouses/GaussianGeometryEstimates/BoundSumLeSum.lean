import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialBelowCondition

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSupportMonomialCondition_4

theorem resInProof_11 (A : SubmoduleMaskElimMaskData) (P : A.PrImpl) {y : A.M.F} {δ R : ℝ} (hy : StepLogCondition y δ R) : StepLogCondition (A.resInProof P y) δ R :=
  hy.isometryOfDistEq _ _ _

theorem measureEqIoc (A : SubmoduleMaskElimMaskData) (P : A.PrImpl) {y z : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) (hz : BinaryForms.IsIntegerStepWithin z R) :
    ∫ p, |p.1 - p.2| ∂ L2Filtration.jointRankMeasure (A.resInProof P (y ⊞₂ z)) (A.resInProof P y ⊞₂ A.resInProof P z) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        RealValuedLattice.rel ((A.resInProof P (y ⊞₂ z)).step (i : ℝ)) ((A.resInProof P y ⊞₂ A.resInProof P z).step (i : ℝ)) := by
  have my : StepLogCondition y 1 R := supportMonomialIff.2 hy
  have idealMvPolynomial : StepLogCondition z 1 R := supportMonomialIff.2 hz
  have hw := resInProof_11 A P (my.box one_pos idealMvPolynomial)
  have hw' := (resInProof_11 A P my).box one_pos (resInProof_11 A P idealMvPolynomial)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [L2Filtration.measureEqRel (by simp only [SubmoduleMaskElimMaskData.resIdentity_2, L2Filtration.addIdentity]),
    integralEqIoc one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => RealValuedLattice.relEqZero (by rw [hw'.existsComputableEffectiveCase.low a (two ▸ ha)]; exact le_top))
      (fun a ha => RealValuedLattice.relEqZero (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end PrimesSupportMonomialCondition_4

open PrimesSupportMonomialCondition_4 in
theorem boundSumLeSum (step : PrimesSupportMonomialCondition_5) (eq : PrimesSupportMonomialCondition_3) : PrimesSupportMonomialCondition_4 := by
  intro A y z R P s xEqZero subringInProof_8 hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i xEqZero subringInProof_8 hy hz
  rw [← Finset.mul_sum] at bound
  simp only [measureEqIoc A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
