module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem normLtOne_5 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb

private theorem padicNormLeOne_4 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private theorem normLtOne_3 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private theorem normLtOne_12 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact normLtOne_3 ha (by rwa [norm_neg])

private theorem padicNormLeOne_3 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

private theorem normLeOneInProof_11 (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  exact_mod_cast Padic.norm_int_le_one (n : ℤ)

private theorem normLtOne_19 (W : WeierstrassCurve ℚ_[p]) {x y : ℚ_[p]}
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (hNormLtOne : ‖W.b₄‖ < 1)
    (hNormLtOne_2 : ‖W.b₆‖ < 1) (hNormLtOne_3 : ‖W.b₈‖ < 1) (heq : W.toAffine.Equation x y) (hx : ‖x‖ ≤ 1)
    (hA : ‖2 * y + W.a₁ * x + W.a₃‖ < 1)
    (hB : ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1) : ‖x‖ < 1 := by
  rw [Affine.equation_iff] at heq
  set A := 2 * y + W.a₁ * x + W.a₃
  set B := W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
  have hMulMemLattice : ‖2 * x‖ ≤ 1 := padicNormLeOne_4 (by exact_mod_cast normLeOneInProof_11 2) hx
  have hValuationEqBy_5 : ‖3 * x‖ ≤ 1 := padicNormLeOne_4 (by exact_mod_cast normLeOneInProof_11 3) hx
  have hOneBound_24 : ‖x ^ 2 * (W.b₂ + 4 * x)‖ < 1 := by
    have e : x ^ 2 * (W.b₂ + 4 * x) = A * A - 2 * x * W.b₄ - W.b₆ := by
      simp only [A, b₂, b₄, b₆]; linear_combination (-4) * heq
    rw [e]
    exact normLtOne_12 (normLtOne_12 (normLtOne_5 hA.le hA) (normLtOne_5 hMulMemLattice hNormLtOne))
      hNormLtOne_2
  have hOneBound_31 : ‖x ^ 3 * (W.b₂ + 3 * x)‖ < 1 := by
    have e : x ^ 3 * (W.b₂ + 3 * x) = W.a₁ * A * B - B * B + (W.a₂ + 3 * x) * A * A - W.b₈ -
        3 * x * W.b₆ - 3 * x * x * W.b₄ := by
      simp only [A, B, b₂, b₄, b₆, b₈]
      linear_combination (-(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x)) * heq
    rw [e]
    have hMapA := padicNormLeOne_4 h₁ hA.le
    have hMapA_2 := padicNormLeOne_4 (padicNormLeOne_3 h₂ hValuationEqBy_5) hA.le
    exact normLtOne_12 (normLtOne_12 (normLtOne_12 (normLtOne_3
      (normLtOne_12 (normLtOne_5 hMapA hB) (normLtOne_5 hB.le hB))
      (normLtOne_5 hMapA_2 hA)) hNormLtOne_3) (normLtOne_5 hValuationEqBy_5 hNormLtOne_2))
      (normLtOne_5 (padicNormLeOne_4 hValuationEqBy_5 hx) hNormLtOne)
  by_contra hlt
  have hx₁ : ‖x‖ = 1 := le_antisymm hx (not_lt.1 hlt)
  rw [norm_mul, norm_pow, hx₁, one_pow, one_mul] at hOneBound_24 hOneBound_31
  have hdiff : x = W.b₂ + 4 * x - (W.b₂ + 3 * x) := by ring
  exact hlt (hdiff ▸ normLtOne_12 hOneBound_24 hOneBound_31)

theorem algebraMapPadicInt : PrimeWeierstrassCurveCondition_15 := by
  intro p _ W x y hW heq ⟨hx, hA, hB⟩
  obtain ⟨-, h₄, h₆, h₈, -⟩ := hW
  have hcoe (z : ℤ_[p]) : algebraMap ℤ_[p] ℚ_[p] z = z := PadicInt.algebraMap_apply z
  refine normLtOne_19 _ ?_ ?_ ?_ ?_ ?_ heq hx ?_ ?_ <;>
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_b₄, map_b₆, map_b₈,
      hcoe, ← PadicInt.norm_def, PadicInt.norm_le_one, PadicInt.norm_lt_one_iff_dvd] at *
  exacts [h₈.trans h₄, h₈.trans h₆, h₈, hA, hB]

end Corollaries
