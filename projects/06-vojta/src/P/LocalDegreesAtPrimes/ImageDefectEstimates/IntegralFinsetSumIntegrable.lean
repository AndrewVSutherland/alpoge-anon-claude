import P.LocalDegreesAtPrimes.ImageDefectEstimates.RangeMatrixCondition

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace RangeMatrixCondition

theorem iocIffSub {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem stepEqRange_2 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : A.F × A.F} (hp : E.subalgebraMvPolynomial p) (a : ℝ) :
    A.asIdealEqP ((E.ringHomBound p).step a) = ∑ j ∈ Finset.range (2 * E.sumR),
      (Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j)).indicator
        (fun _ => A.asIdealEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))) a := by
  rw [E.stepEqComapDistinct hp]
  simp only [Set.indicator_apply, iocIffSub]
  have hidx : E.sectionCoeffCountAt a = ((E.sumR : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.sectionCoeffCountAt a = e at hidx ⊢
  by_cases h1 : (E.sumR : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), SubmoduleSystem.Sub.sIdentity_2 (E.sections 0) ⊥, SubmoduleSystem.Sub.subEqBot_2,
      A.degEqZero]
  by_cases h2 : ⌈a⌉ ≤ -(E.sumR : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.topIdentity_12 hp (by omega), A.degEqZero_2]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]

end RangeMatrixCondition

open RangeMatrixCondition in
theorem integralFinsetSumIntegrable : RangeMatrixCondition := by
  intro A k E p hp
  rw [SubmoduleMaskElimMaskData.D, funext (stepEqRange_2 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
