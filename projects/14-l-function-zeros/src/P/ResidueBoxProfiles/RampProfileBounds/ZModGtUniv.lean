module
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LocLeMul
public import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HantiConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.ShiftedCoefficientFamilies Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem measurableCondition_11 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) : ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem zModGtCore_2 (P : Nat.Primes) (n : ℕ) (a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, MeasurableCondition n (a' α))
    (c : ℝ≥0) (v : SpecAlgebraicClosureCarrier) :
    Eqv fun E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => c • coreInProof_5 (w := w) P n (fun φ l => a' (φ, l)) E v := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ c]
  congr 1
  by_cases h7 : 7 ≤ (P : ℕ)
  · exact TableGenTheory.locUnfold_2 P n h7 (fun φ l => a' (φ, l)) (fun φ i => ha (φ, i)) v hE γ
  · unfold coreInProof_5
    simp only [h7, ↓reduceDIte]
    exact ArithmeticProofFramework.ResidueGeometry.valueEqZero_4 γ

theorem zModGtUniv (P : Nat.Primes) (n : ℕ) {k : ℕ} (ν : Fin k → ℤ) (nd : Fin k → SpecAlgebraicClosureCarrier) (t : ℝ≥0)
    (c ρ₀ : Fin k → ℝ≥0) (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hst : ∀ i α, MeasurableCondition n (g i α))
    (C : ℝ≥0) (pt : ℤ × ℤ) :
    Eqv fun E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) =>
      C • fibZMod (P : ℕ) (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν i))) (onePointZMod_20 (w := w) P n ν nd t c ρ₀ g E)
        (onePointZMod_21 (P : ℕ) pt) := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ C, actSubmoduleGt]
  congr 2
  funext u
  unfold onePointZMod_20
  split_ifs with h
  · exact zModGtCore_2 P n (fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ h.choose) • g h.choose α)
      (fun α => measurableCondition_11 (hst _ α) _) (t * c h.choose) (nd h.choose) γ E hE
  · exact ArithmeticProofFramework.ResidueGeometry.valueEqZero_4 γ

end ArtinLSeries.CutOutInWeightImpl.HantiConstSmulTheory
