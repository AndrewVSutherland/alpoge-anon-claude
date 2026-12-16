import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialBelowCondition

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SupportMonomialScalarColumnImage

theorem scalarColumnImageNonneg (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.scalarColumnImage ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem summableGtLog_2 (eq : PrimesSupportMonomialCondition_3) (fin : SupportMonomialSummableCondition) {A : SubmoduleMaskElimMaskData} {y z : A.M.F} {R : ℕ} (xEqZero : A.RangeStepCondition y)
    (subringInProof_8 : A.RangeStepCondition z) (hy : BinaryForms.IsIntegerStepWithin y R) (hz : BinaryForms.IsIntegerStepWithin z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.scalarColumnImage ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i xEqZero subringInProof_8 hy hz).2

theorem stepEqIoc_3 {A : SubmoduleMaskElimMaskData} {y : A.M.F} {R : ℝ} (hy : StepLogCondition y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.asIdealEqP (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.asIdealEqP (y.step (i * 1)) :=
  StepLogCondition.stepEqIoc one_pos hy A.asIdealEqP A.degEqZero A.degEqZero_2 (by rwa [mul_one])

theorem primesLeLog (merge : ConvIndexTheory.SubPrimesCondition) (sup : SummableNeTopOfTsumNeTopTheory.SubCondition_5) {A : SubmoduleMaskElimMaskData} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (xEqZero : A.RangeStepCondition y) (subringInProof_8 : A.RangeStepCondition z) (hy : BinaryForms.IsIntegerStepWithin y R) (hz : BinaryForms.IsIntegerStepWithin z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.scalarColumnImage ℓ y z ≤
      A.D y + A.D z - A.D (y ⊞₂ z) + 96 * R * Real.log (2 * R) := by
  have my : StepLogCondition y 1 R := supportMonomialIff.2 hy
  have idealMvPolynomial : StepLogCondition z 1 R := supportMonomialIff.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) xEqZero subringInProof_8 my idealMvPolynomial A.asIdealEqP A.degEqZero (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have isIntegralZMod := stepEqIoc_3 my (r := R) le_rfl
  have isIntegralInProof := stepEqIoc_3 idealMvPolynomial (r := R) le_rfl
  have hBoxIdentity_4 := stepEqIoc_3 (my.box one_pos idealMvPolynomial) (r := 2 * R) (by push_cast; linarith)
  push_cast at hBoxIdentity_4
  simp only [SubmoduleMaskElimMaskData.D, isIntegralZMod, isIntegralInProof, hBoxIdentity_4]
  linarith

end SupportMonomialScalarColumnImage

open SupportMonomialScalarColumnImage in
theorem finSumLeTsum (merge : ConvIndexTheory.SubPrimesCondition) (sup : SummableNeTopOfTsumNeTopTheory.SubCondition_5) (eq : PrimesSupportMonomialCondition_3)
    (fin : SupportMonomialSummableCondition) : SupportMonomialScalarColumnImage := by
  intro A y z R hR xEqZero subringInProof_8 hy hz
  refine ⟨fun ℓ => scalarColumnImageNonneg A ℓ y z, fun s => ?_⟩
  have hs := (summableGtLog_2 eq fin xEqZero subringInProof_8 hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scalarColumnImageNonneg A ℓ y z)
  have ht := primesLeLog merge sup hR xEqZero subringInProof_8 hy hz
  have differentiableOnEqExp : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.scalarColumnImage _ y z)]
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
