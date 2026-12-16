module
public import P.GaussianGeometryMethod.UltralimitSequences.IsCMCondition
public import P.WittLinearExtension.WittFrames.DepthClip
public import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
open UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData}

theorem tendstoGtLog_16 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (R.hJImpl.mono_left R.hU)

theorem tendstoGtLog_18 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendstoGtLog_16 (R := R)).const_mul k |>.const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' (((R.hJImpl.mono_left R.hU).eventually_gt_atTop 0).mono fun i hi => ?_)
  field_simp

end ArithmeticProofFramework.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
