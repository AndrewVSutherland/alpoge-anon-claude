module
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ParameterInequalities.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

private def quantitativeInProof_27 : w.CharZeroInjectiveCondition := ⟨∅, fun _ => L2Point.o, fun q => (w.surjectiveIffValuation q).integralIdentityEqZero⟩

private theorem suppLogEqHeight_4 (x : w.W.M.F) : w.suppLog (quantitativeInProof_27 w) x = w.heightImpl x := by
  simp [SubmoduleMaskElimMaskData.suppLog, quantitativeInProof_27]

theorem PairMemDomUpperData.heightLeDist {x : w.W.M.F} {R B e δ : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e) (hδ : 0 < δ) :
    ∃ y : w.W.M.F, w.RangeStepCondition y ∧ StepLogCondition y δ (R + 2 * δ) ∧ w.heightImpl y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.firstMoment| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, spanUniv_33⟩ := hy₀.inlBound hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, spanUniv_33⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold StepLogCondition
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem PairMemDomUpperData.logBound_41 {y z : w.W.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (xEqZero : w.RangeStepCondition y)
    (subringInProof_8 : w.RangeStepCondition z) (hy : StepLogCondition y δ S) (hz : StepLogCondition z δ S) :
    w.heightImpl (y ⊞₂ z) ≤ w.heightImpl y + w.heightImpl z + w.algebraMapInProof * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset (valuationSubringInProof L), ∑ p ∈ s, w.resMatrix p y z S * w.logCard p ≤
        w.heightImpl y + w.heightImpl z + w.algebraMapInProof * S * Real.log (2 * S / δ)) ∧
      ∀ p : valuationSubringInProof L, dist (w.resInProof p (y ⊞₂ z)) (w.resInProof p y ⊞₂ w.resInProof p z) ^ 2 ≤ 8 * S * w.resMatrix p y z S := by
  have hS0 : 0 < S := hδ.trans_le hS
  have hPowEqMatrix : ∀ s : Finset (valuationSubringInProof L), w.heightImpl (y ⊞₂ z) + ∑ p ∈ s, w.logCard p * w.resMatrix p y z S ≤
      w.heightImpl y + w.heightImpl z + w.algebraMapInProof * S * Real.log (2 * S / δ) := by
    intro s
    have h := w.algebraMapInProof_5.box y z δ S hδ hS xEqZero subringInProof_8 hy hz (quantitativeInProof_27 w) s (fun _ _ q hq => by simp [quantitativeInProof_27] at hq)
    simpa only [suppLogEqHeight_4] using h
  refine ⟨?_, fun s => ?_, fun p => ?_⟩
  · simpa using hPowEqMatrix ∅
  · have h0 := Ext.heightNonneg w.toExt (Ext.piFiniteIccLe w.toExt xEqZero subringInProof_8)
    have h1 := hPowEqMatrix s
    have h2 : ∑ p ∈ s, w.resMatrix p y z S * w.logCard p = ∑ p ∈ s, w.logCard p * w.resMatrix p y z S :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    linarith
  · have e := SubmoduleMaskElimMaskData.distEqMul_3 w.toSubmoduleMaskElimMaskData p xEqZero subringInProof_8 hS0
    have i := SubmoduleMaskElimMaskData.matrixBound_14 w.toSubmoduleMaskElimMaskData p y z
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
