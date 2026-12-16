module
public import Mathlib
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement

variable {F : Type} [Field F] [NumberField F]

theorem finrankStrictBound_5 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem valueNonneg_2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) finrankStrictBound_5.le

@[simp] theorem valueEqZero_19 : ht (0 : F) = 0 := by simp [ht]

@[simp] theorem singleIdentity_7 : ht (1 : F) = 0 := by simp [ht]

@[simp] theorem unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by simp [ht, Height.logHeight₁_neg]

@[simp] theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by simp [ht, Height.logHeight₁_inv]

theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) finrankStrictBound_5.le

theorem addLeLog_2 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  have p := finrankStrictBound_5 (F := F)
  rw [ht, ht, ht, div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using mulLeAdd_2 x y⁻¹

theorem powEqMul_3 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem prodLeSum_3 {α : Type*} (s : Finset α) (x : α → F) : ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  simp only [ht, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) finrankStrictBound_5.le

theorem sumLeCard_2 {α : Type*} (s : Finset α) (x : α → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  have p := finrankStrictBound_5 (F := F)
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem logBound_10 (N : ℕ) : ht (N : F) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := sumLeCard_2 (F := F) (Finset.range N) fun _ => 1
    simpa using this

end Arithmetic.CurveReduction
