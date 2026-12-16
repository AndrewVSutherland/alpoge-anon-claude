module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework

private def aevalEqRange (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem iocIdentity (s : ℝ) :
    aevalEqRange s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b; simp only [aevalEqRange, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; grind
private theorem iocIdentity_6 (s b : ℝ) :
    |aevalEqRange s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [aevalEqRange, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; split_ifs <;> norm_num <;> grind
private theorem integrableIcc (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) := by
  exact continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
private theorem integrableIoo (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) := by
  exact (continuous_one.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo
private theorem ioiEqPow (s : ℝ) : ∫ b, aevalEqRange s b = s := by
  rw [iocIdentity, integral_sub (integrableIcc 0 s) (integrableIoo s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub, max_zero_sub_eq_self]
private theorem integralIdentity_6 (s : ℝ) : ∫ b, |aevalEqRange s b| = |s| := by
  simp only [iocIdentity_6]
  rw [integral_add (integrableIcc 0 s) (integrableIoo s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrableGtVolume (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => aevalEqRange (X q.1) q.2) (μ.prod volume) := by
  have hm : Measurable fun q : Ω × ℝ => aevalEqRange (X q.1) q.2 :=
    (Measurable.ite (measurableSet_le measurable_snd (hX.comp measurable_fst)) measurable_const
      measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
        measurable_const)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · show Integrable (aevalEqRange (X ω)); rw [iocIdentity]; exact (integrableIcc _ _).sub (integrableIoo _ _)
  · simpa only [Real.norm_eq_abs, integralIdentity_6] using int.abs
private theorem realEqIntegral_2 (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, aevalEqRange (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have h1 : Integrable (fun ω => if b ≤ X ω then (1 : ℝ) else 0) μ :=
    ((integrable_const (1 : ℝ)).indicator hm).congr (.of_forall fun ω => by simp [indicator_apply])
  simp only [aevalEqRange, integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
    ← integral_indicator_one hm]
  simp [indicator_apply]
theorem integrableGtReal (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simpa only [realEqIntegral_2 hX] using (integrableGtVolume hX int).integral_prod_right
theorem realEqIntegral (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [realEqIntegral_2 hX]
  rw [← integral_integral_swap (f := fun ω b => aevalEqRange (X ω) b) (integrableGtVolume hX int)]
  simp only [ioiEqPow]
end ArithmeticProofFramework
