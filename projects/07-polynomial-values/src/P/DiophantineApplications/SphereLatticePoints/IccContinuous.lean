module

public import P.DiophantineApplications.SphereLatticePoints.LiftCardConditionCondition
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
open UnitAddTorus MeasureTheory

namespace IccExpCondition

theorem mFourierEqExp (k : ℤ) (x t : ℝ) :
    mFourier ![k, k ^ 3] ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm
        ((x : UnitAddCircle), (t : UnitAddCircle))) =
      Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two]
  simp [MeasurableEquiv.piFinTwo]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem integrableInProof_16 {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integralEqMeasurableEquiv {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ z, f z = ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      f ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm ((x : UnitAddCircle), (t : UnitAddCircle))) := by
  set e := MeasurableEquiv.piFinTwo fun _ : Fin 2 => UnitAddCircle
  have hp : MeasurePreserving e.symm volume volume := (volume_preserving_piFinTwo _).symm
  rw [← hp.integral_comp' f]
  have hi : Integrable (fun p => f (e.symm p)) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrableInProof_16 hf)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have h1 : ∀ u : UnitAddCircle, ∫ v, f (e.symm (u, v)) = ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle))) :=
    fun u => by simpa using (UnitAddCircle.intervalIntegral_preimage 0 fun v => f (e.symm (u, v))).symm
  simp_rw [h1]
  simpa using (UnitAddCircle.intervalIntegral_preimage 0
    fun u => ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle)))).symm

theorem continuousInProof_47 (I : Finset ℤ) (a : ℤ → ℂ) : Continuous (mFourierInProof I a) := by
  unfold mFourierInProof
  fun_prop

end IccExpCondition

theorem iccContinuous : IccExpCondition := by
  intro N a
  rw [IccExpCondition.integralEqMeasurableEquiv (f := fun z => ‖mFourierInProof (Finset.Icc (-(N : ℤ)) N) a z‖ ^ 8)
    ((IccExpCondition.continuousInProof_47 _ a).norm.pow 8)]
  simp only [mFourierInProof, IccExpCondition.mFourierEqExp]

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
