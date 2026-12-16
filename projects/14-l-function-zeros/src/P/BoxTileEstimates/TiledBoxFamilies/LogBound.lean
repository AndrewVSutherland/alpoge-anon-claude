module
public import P.BoxTileEstimates.TiledBoxFamilies.BoxZMod
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem logBound_236 {X : MixedSampleSpace → Bool} (hX : Loc X) {p : ℝ} (hp : eventProbability (fun o => X o = true) ≤ p) (hp2 : p ≤ 1 / 2) :
    H X ≤ p * Real.log (1 / p) + 2 * p := by
  have hq0Impl : 0 ≤ eventProbability (fun o => X o = true) := ExportDependsOnTheory.valueNonneg_6 _
  have hp0 : 0 ≤ p := hq0Impl.trans hp
  have hf := binEntropyBound_2 hX false
  have hcg : (eventProbability fun ω => X ω ≠ false) = eventProbability (fun o => X o = true) := ExportDependsOnTheory.propextSubmoduleEq fun ω => by simp
  rw [hcg] at hf
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hf
  have hmono : Real.binEntropy (eventProbability fun o => X o = true) ≤ Real.binEntropy p :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hq0Impl, by linarith⟩ ⟨hp0, by linarith⟩ hp
  have hl2Impl := Real.log_two_lt_d9
  have hLogEqLogPos_3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hIcoEqLeRfl : 0 < 1 - p := by linarith
  have submoduleDep_17 : Real.binEntropy p ≤ p * Real.log (1 / p) + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 := Real.negMulLog_le_one_sub_self hIcoEqLeRfl.le
    have h2 : Real.negMulLog p = p * Real.log (1 / p) := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    linarith
  have hq2Impl : (eventProbability fun o => X o = true) * Real.log 2 ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hp hLogEqLogPos_3.le, mul_le_mul_of_nonneg_left hl2Impl.le hp0]
  linarith

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory
