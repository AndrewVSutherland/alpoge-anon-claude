import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesLogCondition

open MeasureTheory
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace IocStepCondition

theorem iocIff (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem stepEqZero_2 {A : SubmoduleMaskElimMaskData} {y : A.M.F} {R : ℕ} (hl : BinaryForms.IsIntegerStepWithin y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.asIdealEqP (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, SubmoduleMaskElimMaskData.degEqZero_2]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, SubmoduleMaskElimMaskData.degEqZero]

theorem stepEqIoc_2 {A : SubmoduleMaskElimMaskData} {y : A.M.F} {R : ℕ} (hl : BinaryForms.IsIntegerStepWithin y R) (a : ℝ) :
    A.asIdealEqP (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.asIdealEqP (y.step i)) a := by
  simp only [Set.indicator_apply, iocIff, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact stepEqZero_2 hl h

theorem iocEqC (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end IocStepCondition

theorem iocIntegrable : IocStepCondition := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.asIdealEqP (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [SubmoduleMaskElimMaskData.D, funext (IocStepCondition.stepEqIoc_2 hl), integral_finsetSum _ hint]
  simp only [IocStepCondition.iocEqC]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
