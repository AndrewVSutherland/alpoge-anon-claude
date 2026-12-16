module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem rangeStep_10.matrixBound_59 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (p p' y y' : X) :
    conePairing y y' - √(dist p p' ^ 2 + radius y ^ 2 - 2 * (conePairing p' y - conePairing p y)) * radius y' ≤ conePairing p' y' - conePairing p y' := by
  have signIdentity : dist (p ⊞₂ y) p' ^ 2 ≤ dist p p' ^ 2 + radius y ^ 2 - 2 * (conePairing p' y - conePairing p y) := by
    rw [integrableOnEqIoi, powEqMatrix, integrableOnEqIoi p p', matrixIdentity (p ⊞₂ y) p', matrixIdentity p p']; linarith [matrixBound p' p y]
  have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le signIdentity) (valueNonneg y')
  linarith [matrixBound y' p y, matrixLeDist y' (p ⊞₂ y) p', matrixIdentity y y', matrixIdentity p y', matrixIdentity p' y']

namespace SaturatedFiltration
variable (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def botValBotGt (z z' : M.F) (q : ℕ) : ℝ := conePairing (subInProof_25 z' q) (c.supportMemIdeal g hg q) - conePairing (subInProof_25 z q) (c.supportMemIdeal g hg q)

theorem tendstoGtAtTop_33 (z z' : M.F) :
    Tendsto (fun q : ℕ => c.botValBotGt hg z z' q / q) atTop (𝓝 (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) := by
  refine ((c.tendstoGtMatrix_2 hg z').sub (c.tendstoGtMatrix_2 hg z)).congr fun q => by
    rw [botValBotGt, ← sub_div]; ring_nf
end SaturatedFiltration

theorem rangeStep_10.aLeB_12 {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (hvImpl : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu hvImpl fun q => div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q)

theorem rangeStep_10.tendstoGtAtTop_17 (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) :=
  tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _ hq =>
    (mul_div_cancel_left₀ a (Nat.cast_ne_zero.2 hq)).symm

theorem rangeStep_10.mulIdentity_361 (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [show √q * a * (√q * b) = (√q * √q) * (a * b) by ring, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end BinaryForms
end ArithmeticProofFramework
