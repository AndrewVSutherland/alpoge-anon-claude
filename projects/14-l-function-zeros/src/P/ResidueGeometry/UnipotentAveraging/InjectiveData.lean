module

public import P.ResidueGeometry.ResidueFamilies.AppSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι]
theorem onePointIdentity_5 (a : K) : BinaryForms.toZeroMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem onePointNeZero (a : K) : (BinaryForms.toZeroMatrix (a : OnePoint K)).det ≠ 0 := by
  simp [onePointIdentity_5, Matrix.det_fin_two_of]
theorem pairwiseNeOnePoint {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    BinaryForms.toZeroMatrix (c v : OnePoint K) 0 0 * BinaryForms.toZeroMatrix (c w : OnePoint K) 0 1 ≠
      BinaryForms.toZeroMatrix (c v : OnePoint K) 0 1 * BinaryForms.toZeroMatrix (c w : OnePoint K) 0 0 := fun v w hvw heq =>
  hvw (h (by simpa [onePointIdentity_5] using heq : c w = c v).symm)
theorem ceilNonposCastOne (U : M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U : M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop _ (by norm_num),
    L2Filtration.stepEqBot_3 _ (by norm_num)⟩
  have h0 : a ≤ 0 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  have h1 : a ≤ 1 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2Filtration.stepEqBot_2, h0, h1]
def dataInProof_2 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) :
    BinaryForms.Data M k where
  g v := BinaryForms.toZeroMatrix (c v : OnePoint K)
  det v := onePointNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePoint h
  z v := L2Filtration.ofLatticeElement (U v)
  R _ := 1
  int v := ceilNonposCastOne (U v)
def subInProof_72 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit :=
  z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def injectiveData (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι)
    (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((dataInProof_2 (ν ∘ σ) h fun v => subInProof_72 ϑ r (z (σ v)) v).h hM).fiber (s, 1)).shift (-(r * ϑ))
  else 0
open Classical in
def injectiveData_2 (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) :
    ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((dataInProof_2 (ν ∘ σ) h fun v => subInProof_72 ϑ r (z (σ v)) v).h hM).ringHomEqSupport
  else 0

end ArithmeticProofFramework.ResidueGeometry
