import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition3

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework RadialMetricAction

namespace PrimeNeZeroCondition_74

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ} (botInProof_2 : (c + 2) * radius z ^ 2 - κ ≤ conePairing h z)
    (hDistLeMul : dist h V ≤ c * radius z) (hzV : conePairing z V = 2 * radius z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := matrixBound h (c • z) V
  rw [matrixIdentity_2] at hy
  have hn := powEqMatrix (c • z) V
  rw [valuationIdentity_3, matrixIdentity_4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [integrableOnEqIoi] at hsq
  have hd := integrableOnEqIoi h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem distEqMul_6 {z V : X} {κ : ℝ} (hVV : conePairing V V + 4 * radius z ^ 2 - 4 * conePairing z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := integrableOnEqIoi V ((2 : ℝ≥0) • z)
  rw [valuationIdentity_3, matrixIdentity_2, ← matrixEqPow, matrixIdentity V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf

theorem distBound_163 (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← addIdentity_5 c 2 z]
  simpa using distBound (c • z) V (c • z) ((2 : ℝ≥0) • z)

end PrimeNeZeroCondition_74

theorem distDistTriangle : PrimeNeZeroCondition_74 := by
  intro p _ _ W h z V c κ botInProof_2 hDistLeMul hzV hVV
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (PrimeNeZeroCondition_74.distNonpos_2 botInProof_2 hDistLeMul hzV) (PrimeNeZeroCondition_74.distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, PrimeNeZeroCondition_74.distEqMul_6 hVV]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
