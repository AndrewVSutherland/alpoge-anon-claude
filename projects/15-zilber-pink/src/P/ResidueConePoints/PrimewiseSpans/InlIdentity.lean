module
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.ResidueConePoints.ProfileSpans.ValuePos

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

private theorem spanIdentity_135 {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.evalEqZero_2 (boxSum s u) = boxSum s fun i => c.evalEqZero_2 (u i) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp [c.valueEqZero_31]
  | cons x l ih => simp [c.coneIdentityMatrixEq, ih]

private theorem spanEqZero_15 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (s : Finset ι) {u : ι → X}
    (h : ∀ i, u i = 0) : boxSum s u = 0 := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem coreIdentity (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.lNeCard P n a E = (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P hP) n a fun o α => E α o) := by
  unfold PairMemDomUpperData.lNeCard Cone.lNeCard
  rw [spanIdentity_135]
  congr 1
  funext α
  simp [PairMemDomUpperData.coneImpl, hP]

theorem addIdentity_18 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) (hb : ∀ α, MeasurableCondition n (b α))
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    w.lNeCard P n (a + b) E = w.lNeCard P n a E ⊞₂ w.lNeCard P n b E := by
  rw [coreIdentity w P hP, coreIdentity w P hP, coreIdentity w P hP, Cone.addIdentity_18 (w.sys P hP) ha hb hE,
    Core.coneIdentityMatrixEq]

theorem coreIdentityConeEq {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) (t : ℝ≥0)
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    w.lNeCard P n (t • a) E = t • w.lNeCard P n a E := by
  rw [coreIdentity w P hP, coreIdentity w P hP, Cone.coreIdentityConeEq (w.sys P hP) ha t hE, Core.isometryDistEqEq]

theorem valueEqZero_58 {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    w.lNeCard P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [coreIdentity w P hP]
  have h0 : Cone.lNeCard (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.lNeCard
    exact spanEqZero_15 _ fun α => Cone.valueEqZero_37 (w.sys P hP) ((iffCardSubmoduleIndep.1 hE).1 α)
  rw [h0, Core.valueEqZero_31]

theorem locIdentity_9 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) (g : mixedRenamingGroup)
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    g • w.lNeCard P n a E = w.lNeCard P n a fun α => moveVar g (E α) := by
  rw [coreIdentity w P hP, coreIdentity w P hP, ← Core.submoduleLocEq]
  congr 1
  exact (Cone.spanIdentityEqv (w.sys P hP) ha).eqv g _ hE

theorem inlIdentity_7 {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α))
    {E : σ ⊕ τ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    w.lNeCard P n a E = w.lNeCard P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.lNeCard P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [coreIdentity w P hP, coreIdentity w P hP, coreIdentity w P hP, Cone.inlIdentity_7 (w.sys P hP) ha hE,
    Core.coneIdentityMatrixEq]

end PairMemDomUpperData

end ZeroFreeHalfPlane
