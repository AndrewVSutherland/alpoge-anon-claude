module
public import P.GaloisPrimeEstimates.ProfileRealization.OneDivLeOneDivOfLeSqrtLog
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.FamilyCondition.inlConditionLeDist {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} (ht : w.lamInProof ω S n a V) {B e : ℝ}
    (he : e ≤ 3 / 2) (h : w.FamilyCondition ω S n a V B e) {ν : ℝ} (hν : 1 ≤ ν) (hPowBound_82 : ν ≤ S ^ 2)
    (sqrtLog_7 : ∀ P ∈ ω.S, ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun o α => E α o) →
      radius (w.derivationInProof.lNeCard P n (a P) E) ≤ ν) :
    w.PrimesIsRatCondition ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h
  have ht' := ht
  unfold PairMemDomUpperData.lamInProof at ht'
  classical
  let E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then ((ht'.2.2 P hP).2.2.2).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.SubmoduleCondition_2 P n (rankLeMinpoly S) (E P) V := by
    intro P hP
    have numInProof_6 : E P = ((ht'.2.2 P hP).2.2.2).choose := dif_pos hP
    rw [numInProof_6]
    exact ((ht'.2.2 P hP).2.2.2).choose_spec
  have hUnfoldIdentity : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
  have hMap_7 : ∀ P ∈ ω.S, w.SubmoduleCondition_2 P n (4 * rankLeMinpoly S) (E P) V := by
    intro P hP
    obtain ⟨hu, hpr⟩ := hE P hP
    exact And.intro hu fun α => (hpr α).trans (by linarith)
  have hR : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine w.sqrtLog_2 hreg ht hy hR hν hPowBound_82 sqrtLog_7 E hMap_7 rEqZero he hfe ?_
  have hQ : ∀ P ∈ ω.S, dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) (E P)) ≤ f P + S⁻¹ ^ 2 := by
    intro P hP
    have h1 := hf P hP (E P) (hE P hP)
    have h2 : 0 ≤ S⁻¹ ^ 2 := by positivity
    linarith
  exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.arithmeticInProof_4 _ hQ) (pow_nonneg (inv_nonneg.mpr hS0) 9)
    fun _ _ hP => hP

end ZeroFreeHalfPlane.Field.QuantitativeImpl
