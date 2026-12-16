module

public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {ι : Type} [Fintype ι]

def mulExpect (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem valueNonneg_81 (f : ι → ℝ) : 0 ≤ mulExpect f := Real.sqrt_nonneg _

theorem powIdentity_94 (f : ι → ℝ) : mulExpect f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun i _ => sq_nonneg (f i))

theorem aBound_2 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : mulExpect f ≤ A :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hA)

theorem sqrtLeSqrtExpectLeExpectLe {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : mulExpect f ≤ mulExpect g :=
  aBound_2 (valueNonneg_81 g) <| (powIdentity_94 g).symm ▸
    Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2

theorem cIdentity_9 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : mulExpect (fun _ : ι => c) = c := by
  rw [mulExpect, Fintype.expect_const, Real.sqrt_sq hc]

theorem mulIdentity_335 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : mulExpect (fun i => c * f i) = c * mulExpect f := by
  simp_rw [mulExpect, mul_pow, ← Finset.mul_expect, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem addBound_235 (f g : ι → ℝ) : mulExpect (fun i => f i + g i) ≤ mulExpect f + mulExpect g := by
  refine aBound_2 (add_nonneg (valueNonneg_81 f) (valueNonneg_81 g)) ?_
  have hc : 𝔼 i, f i * g i ≤ mulExpect f * mulExpect g :=
    (le_abs_self _).trans <| (Real.abs_le_sqrt (Finset.expect_mul_sq_le_sq_mul_sq _ f g)).trans_eq
      (Real.sqrt_mul (Finset.expect_nonneg fun i _ => sq_nonneg (f i)) _)
  rw [add_sq, powIdentity_94, powIdentity_94]
  simp_rw [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect]
  linarith

theorem addBound_106 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : mulExpect f ≤ mulExpect g + (c + mulExpect e) := by
  have := addBound_235 (fun _ : ι => c) e
  rw [cIdentity_9 hc] at this
  exact (sqrtLeSqrtExpectLeExpectLe h₀ h).trans ((addBound_235 g _).trans (add_le_add_right this _))

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
