module
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem spanIdentity_117 {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.evalEqZero_2 (boxSum s u) = boxSum s fun i => c.evalEqZero_2 (u i) := by
  unfold boxSum
  induction s.toList with
  | nil => simp [c.valueEqZero_31]
  | cons x l ih => simp [List.map_cons, List.foldr_cons, c.coneIdentityMatrixEq, ih]

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem coreIdentity_9 (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.lNeCard P n a E = (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P hP) n a fun o α => E α o) := by
  unfold PairMemDomUpperData.lNeCard Cone.lNeCard
  rw [spanIdentity_117]
  congr 1
  funext α
  simp only [PairMemDomUpperData.coneImpl, dif_pos hP]

theorem valueEqZero_71 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsUniformLocal fun o α => E α o) : (w.lNeCard P n a E).firstMoment = 0 := by
  rw [coreIdentity_9 w P hP, ((w.core P).submoduleLocEq_2 _).2]
  exact IsPolarToInvariants.eNNRealLeBall ((Cone.spanIdentityEqv (w.sys P hP) ha).isCentered _ hE)

theorem sqrtBound_2 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsUniformLocal fun o α => E α o) :
    radius (w.lNeCard P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [coreIdentity_9 w P hP, ((w.core P).isometryDistEqEq_2 _ 0).2]
  exact Cone.sqrtBound_2 (w.sys P hP) ha h hE

theorem integrableLeDoubleFactorial_2 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsUniformLocal fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.lNeCard P n a E).rankMeasure ∧
      ∫ t, t ^ (2 * k) ∂(w.lNeCard P n a E).rankMeasure ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * radius (w.lNeCard P n a E) ^ (2 * k) := by
  rw [coreIdentity_9 w P hP, ((w.core P).submoduleLocEq_2 _).1, ((w.core P).isometryDistEqEq_2 _ 0).2]
  exact Cone.integrableLeDoubleFactorial (w.sys P hP) ha hE k

theorem updateIdentity {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    w.lNeCard P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.lNeCard P n a E := by
  rw [coreIdentity_9 w P hP, coreIdentity_9 w P hP, ← Cone.updateIdentity (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem distEqCone {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) (hb : ∀ α, MeasurableCondition n (b α))
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    dist (w.lNeCard P n a E) (w.lNeCard P n b E) ^ 2 = ∑ α, Cone.finrankZMod (P : ℕ) n (a α) (b α) := by
  rw [coreIdentity_9 w P hP, coreIdentity_9 w P hP, (w.core P).isometryInProof.dist_eq]
  exact Cone.distEqCone (w.sys P hP) ha hb hE
end PairMemDomUpperData

end ZeroFreeHalfPlane
