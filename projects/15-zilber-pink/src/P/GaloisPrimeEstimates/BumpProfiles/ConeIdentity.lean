module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem measurableCondition {γ : ℝ → ℝ≥0} (measurableInProof_42 : Measurable γ) (hBBound_10 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    MeasurableCondition 1 (digitsInProof γ) := by
  obtain ⟨B, hB⟩ := hBBound_10
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases h : m = 0
    · simp [digitsInProof, h, measurableInProof_42]
    · simp only [digitsInProof, h, if_false]
      exact measurable_const
  · by_cases h : m = 0
    · simp [digitsInProof, h, hB μ]
    · simp [digitsInProof, h]
  · by_cases h : m = 0
    · simp [digitsInProof, h]
    · simp [digitsInProof, h]
  · have : m ≠ 0 := by omega
    simp [digitsInProof, this]

theorem PairMemDomUpperData.coneEqIndicatorIdentity (w : PairMemDomUpperData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (measurableInProof_42 : Measurable γ) (hBBound_10 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsUniformLocal E) :
    w.coneImpl P 1 (digitsInProof γ) E = w.indicatorIdentity P γ (digitAt (P : ℕ) 0 ∘ E) := by
  unfold PairMemDomUpperData.coneImpl PairMemDomUpperData.indicatorIdentity
  rw [dif_pos hP, Cone.spanRangeEqIndicatorIdentity (w.sys P hP) (measurableCondition measurableInProof_42 hBBound_10) (by simp [digitsInProof]) le_rfl hE]
  simp [digitsInProof]

theorem PairMemDomUpperData.coneIdentity_9 (w : PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : w.lNeCard P n a E = w.coneImpl P n (a ()) (E ()) := by
  unfold PairMemDomUpperData.lNeCard
  rw [Finset.univ_unique]
  exact spanIdentity_8 _ _

theorem PairMemDomUpperData.coneIdentity_10 (w : PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.lNeCard P n a E = w.coneImpl P n (a (.inl ())) (E (.inl ())) ⊞₂ w.coneImpl P n (a (.inr ())) (E (.inr ())) := by
  unfold PairMemDomUpperData.lNeCard
  have hu : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by decide
  rw [hu]
  exact LevelLift.spanIdentity_14 (by simp) _

end ZeroFreeHalfPlane
