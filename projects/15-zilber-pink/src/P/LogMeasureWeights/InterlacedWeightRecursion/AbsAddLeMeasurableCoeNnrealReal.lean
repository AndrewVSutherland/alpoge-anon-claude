module
public import Mathlib
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
import P.PrimeDigitModels.WeightApproximation.HUIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.AeOfAllMinLtIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

def MeasurableCondition_2 (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem MeasurableCondition_2.add (hf : MeasurableCondition_2 f) (hg : MeasurableCondition_2 g) : MeasurableCondition_2 (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem MeasurableCondition_2.intermediateFieldGt (hf : MeasurableCondition_2 f) (hg : MeasurableCondition_2 g) : MeasurableCondition_2 (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  show |f μ - g μ| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hC μ) (by rw [abs_neg]; exact hD μ))

theorem MeasurableCondition_2.mul (hf : MeasurableCondition_2 f) (hg : MeasurableCondition_2 g) : MeasurableCondition_2 (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun μ => ?_⟩
  show |f μ * g μ| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ))

theorem MeasurableCondition_2.algebraMapInProof_6 (hf : MeasurableCondition_2 f) (c : ℝ) : MeasurableCondition_2 (fun μ => c * f μ) :=
  MeasurableCondition_2.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem MeasurableCondition_2.mprInProof {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, MeasurableCondition_2 (F i)) :
    MeasurableCondition_2 (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    have hs : MeasurableCondition_2 (fun μ => ∑ i ∈ s, F i μ) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hF : MeasurableCondition_2 (F a) := h a (Finset.mem_insert_self a s)
    simpa [Finset.sum_insert ha] using hF.add hs

theorem MeasurableCondition_2.integrableInProof {p : ℕ} [Fact p.Prime] (hf : MeasurableCondition_2 f) : Integrable f (logMeasure p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hC μ)

theorem measurableConditionGt_4 {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, γ μ ≤ B) :
    MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p γ μ : ℝ)) := by
  refine ⟨(measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo)), B, fun μ => ?_⟩
  simp only [ZeroFreeHalfPlane.aevalEqRange]
  by_cases h : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
  · rw [Set.indicator_of_mem h, NNReal.abs_eq]; exact_mod_cast hB μ h
  · simp [h]

theorem addNonneg_2 {p : ℕ} [Fact p.Prime] (hf : MeasurableCondition_2 f) (hg : MeasurableCondition_2 g) :
    (∫ μ, f μ ∂logMeasure p) + ∫ μ, g μ ∂logMeasure p = ∫ μ, f μ + g μ ∂logMeasure p :=
  (integral_add hf.integrableInProof hg.integrableInProof).symm

theorem isIntegralInProof_7 {p : ℕ} [Fact p.Prime] (hf : MeasurableCondition_2 f) (hg : MeasurableCondition_2 g) :
    (∫ μ, f μ ∂logMeasure p) - ∫ μ, g μ ∂logMeasure p = ∫ μ, f μ - g μ ∂logMeasure p :=
  (integral_sub hf.integrableInProof hg.integrableInProof).symm

theorem integrableGtMeasure (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂logMeasure p = ∫ μ, c * f μ ∂logMeasure p :=
  (integral_const_mul c f).symm

theorem measureIdentity_25 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, MeasurableCondition_2 (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂logMeasure p = ∫ μ, ∑ i ∈ s, F i μ ∂logMeasure p :=
  (integral_finset_sum s fun i hi => (h i hi).integrableInProof).symm

end ZeroFreeHalfPlane.AeOfAllMinLtIffTheory
