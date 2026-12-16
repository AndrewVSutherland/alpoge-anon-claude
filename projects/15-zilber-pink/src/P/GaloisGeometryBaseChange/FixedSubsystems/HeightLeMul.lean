module
public import P.GaloisGeometryBaseChange.FixedSubsystems.SubCondition
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace VolumeRealIccOfLeIntegralNegTheory
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem heightLeMul_4 (y : h.W.M.F) (hy : h.RangeStepCondition y) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hyR : StepCondition y R) (hdegImpl : ∀ a, -h.onePoint (y.step a) ≤ c) : h.heightImpl y ≤ 2 * R * c := by
  have hf : MeasureTheory.Integrable fun a => h.onePoint (y.step a) := h.integrableGtStep_7 hy
  have key : ∀ a, -h.onePoint (y.step a) ≤ (Set.Icc (-R) R).indicator (fun _ => c) a := by
    intro a
    by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha]
      exact hdegImpl a
    · rw [Set.indicator_of_notMem ha]
      rcases not_and_or.mp ha with h1 | h1
      · push_neg at h1
        have htop : y.step a = ⊤ := top_unique (by rw [← hyR.1]; exact y.anti h1.le)
        rw [htop, h.subEqZero_7]
        simp
      · push_neg at h1
        rw [hyR.2 a h1, h.subEqZero_8]
        simp
  have hint : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator (fun _ => c)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))
  unfold heightImpl
  rw [← MeasureTheory.integral_neg]
  calc ∫ a, -h.onePoint (y.step a) ≤ ∫ a, (Set.Icc (-R) R).indicator (fun _ => c) a :=
        MeasureTheory.integral_mono hf.neg hint key
    _ = 2 * R * c := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc]
        simp only [Real.volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul]
        ring

end VolumeRealIccOfLeIntegralNegTheory

end ZeroFreeHalfPlane.Field
