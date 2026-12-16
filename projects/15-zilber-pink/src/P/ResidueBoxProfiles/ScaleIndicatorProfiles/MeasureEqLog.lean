module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle

@[expose] public section

open MeasureTheory
noncomputable section
namespace ZeroFreeHalfPlane.ComplexCarrier
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {p : ℕ} [Fact p.Prime]

theorem measureEqENNReal_2 : logMeasure p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.measureEqVolume (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  exact h

theorem isFiniteMeasureMeasure : IsFiniteMeasure (logMeasure p) :=
  ⟨by rw [measureEqENNReal_2]; exact ENNReal.ofReal_lt_top⟩

theorem measureEqLog : (logMeasure p).real Set.univ = Real.log p := by
  rw [Measure.real, measureEqENNReal_2, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end ZeroFreeHalfPlane.ComplexCarrier
