module

public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition4
public import P.SerreUniformityBounds.TorsionPointValuations.AbsoluteValueHfdef

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve

section negYInProof_3

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (D : Γ)

private def corollariesInProof_346 (k : ℕ) (a : K) : Γ := v a ^ 12 / D ^ k

private lemma addEqMul_86 (k l : ℕ) (a b : K) :
    corollariesInProof_346 v D (k + l) (a * b) = corollariesInProof_346 v D k a * corollariesInProof_346 v D l b := by
  simp only [corollariesInProof_346, map_mul, mul_pow, pow_add, mul_div_mul_comm]

private lemma mulIdentity_1571 (k : ℕ) {u : K} (hu : v u = 1) (a : K) :
    corollariesInProof_346 v D k (u * a) = corollariesInProof_346 v D k a := by
  simp only [corollariesInProof_346, map_mul, hu, one_mul]

private lemma valuationMapNegEq_12 (k : ℕ) (a : K) : corollariesInProof_346 v D k (-a) = corollariesInProof_346 v D k a := by
  simp only [corollariesInProof_346, Valuation.map_neg]

private lemma divEqMulInvMulLeMulLeftLe (k : ℕ) {a b : K} (h : v a ≤ v b) :
    corollariesInProof_346 v D k a ≤ corollariesInProof_346 v D k b := by
  simp only [corollariesInProof_346, div_eq_mul_inv]
  exact mul_le_mul_left (pow_le_pow_left' h 12) _

private lemma addLeMax_53 (k : ℕ) (a b : K) :
    corollariesInProof_346 v D k (a + b) ≤ max (corollariesInProof_346 v D k a) (corollariesInProof_346 v D k b) := by
  rcases le_max_iff.1 (v.map_add a b) with h | h
  · exact le_max_of_le_left (divEqMulInvMulLeMulLeftLe v D k h)
  · exact le_max_of_le_right (divEqMulInvMulLeMulLeftLe v D k h)

private lemma addIdentity_1226 (k : ℕ) {a b : K} (h : corollariesInProof_346 v D k b < corollariesInProof_346 v D k a) :
    corollariesInProof_346 v D k (a + b) = corollariesInProof_346 v D k a := by
  have hvImpl : v b < v a := not_le.mp fun hc => absurd (divEqMulInvMulLeMulLeftLe v D k hc) (not_le.mpr h)
  rw [corollariesInProof_346, v.map_add_eq_of_lt_left hvImpl, corollariesInProof_346]

private lemma addLeOne_6 {k : ℕ} {a b : K} (ha : corollariesInProof_346 v D k a ≤ 1)
    (hb : corollariesInProof_346 v D k b ≤ 1) : corollariesInProof_346 v D k (a + b) ≤ 1 :=
  (addLeMax_53 v D k a b).trans (max_le ha hb)

private lemma addLtOne_4 {k : ℕ} {a b : K} (ha : corollariesInProof_346 v D k a < 1)
    (hb : corollariesInProof_346 v D k b < 1) : corollariesInProof_346 v D k (a + b) < 1 :=
  (addLeMax_53 v D k a b).trans_lt (max_lt ha hb)

private lemma subLeOne_5 {k : ℕ} {a b : K} (ha : corollariesInProof_346 v D k a ≤ 1)
    (hb : corollariesInProof_346 v D k b ≤ 1) : corollariesInProof_346 v D k (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact addLeOne_6 v D ha (by rwa [valuationMapNegEq_12])

private lemma subLtOne_10 {k : ℕ} {a b : K} (ha : corollariesInProof_346 v D k a < 1)
    (hb : corollariesInProof_346 v D k b < 1) : corollariesInProof_346 v D k (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact addLtOne_4 v D ha (by rwa [valuationMapNegEq_12])

private lemma addLeOne_9 {k l : ℕ} {a b : K} (ha : corollariesInProof_346 v D k a ≤ 1)
    (hb : corollariesInProof_346 v D l b ≤ 1) : corollariesInProof_346 v D (k + l) (a * b) ≤ 1 := by
  rw [addEqMul_86]
  exact mul_le_one' ha hb

private lemma addLtOne_3 {k l : ℕ} {a b : K} (ha : corollariesInProof_346 v D k a < 1)
    (hb : corollariesInProof_346 v D l b ≤ 1) : corollariesInProof_346 v D (k + l) (a * b) < 1 := by
  rw [addEqMul_86]
  exact (mul_le_of_le_one_right' hb).trans_lt ha

private lemma oneStrictBound_105 {k l : ℕ} {a b c : K} (hc : c = a * b)
    (hc1 : ¬corollariesInProof_346 v D (k + l) c < 1) (ha : corollariesInProof_346 v D k a < 1) :
    1 < corollariesInProof_346 v D l b := by
  by_contra hb
  rw [hc] at hc1
  exact hc1 (addLtOne_3 v D ha (not_lt.mp hb))

private lemma oneBound_249 {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (hD : D ≠ 0) {a : K} (h : v (a ^ n) ≤ D ^ m) : corollariesInProof_346 v D k a ≤ 1 := by
  rw [corollariesInProof_346, div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_le_pow_left' h e

private lemma oneStrictBound_54 {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (he : e ≠ 0) (hD : D ≠ 0) {a : K} (h : v (a ^ n) < D ^ m) : corollariesInProof_346 v D k a < 1 := by
  rw [corollariesInProof_346, div_lt_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_lt_pow_left₀ h zero_le he

private lemma dLtPow (hD : D ≠ 0) {a : K} (h : 1 < corollariesInProof_346 v D 2 a) :
    D < v (a ^ 6) := by
  by_contra hc
  have hle : v a ^ 12 ≤ D ^ 2 := by
    calc v a ^ 12 = v (a ^ 6) ^ 2 := by rw [map_pow, ← pow_mul]
      _ ≤ D ^ 2 := pow_le_pow_left' (not_lt.mp hc) 2
  exact (not_le.mpr h) ((div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _)).2 hle)

private lemma oneIdentity_461 (hD : D ≠ 0) {a : K} (ha : v a = D) :
    corollariesInProof_346 v D 12 a = 1 := by
  rw [corollariesInProof_346, ha]
  exact div_self (pow_ne_zero _ hD)

private lemma bEqOne {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.mp fun hlt => ?_)
  have := (mul_le_of_le_one_right' hb (a := a)).trans_lt hlt
  rw [h] at this
  exact lt_irrefl _ this

private lemma powEqOne_44 (hv2Impl : v 2 = 1) (hOneIdentity_14 : v 3 = 1) (a b : ℕ) :
    v ((2 : K) ^ a * 3 ^ b) = 1 := by
  simp only [map_mul, map_pow, hv2Impl, hOneIdentity_14, one_pow, one_mul]

end negYInProof_3

section MvPolynomialPolynomialConstBallData

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma powIdentity_292 {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [b₂, b₄, b₆, c₄, c₆]
  linear_combination 1728 * h

private lemma mulLtOne_13 (W : WeierstrassCurve K) (hv2Impl : v 2 = 1)
    (hOneIdentity_14 : v 3 = 1) (hD : v W.Δ ≠ 0) (hc₄ : corollariesInProof_346 v (v W.Δ) 4 W.c₄ ≤ 1)
    (hValueNeZero_19 : corollariesInProof_346 v (v W.Δ) 6 W.c₆ ≤ 1) {X Y : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : corollariesInProof_346 v (v W.Δ) 2 X ≤ 1)
    (hY : corollariesInProof_346 v (v W.Δ) 3 Y < 1) : ¬corollariesInProof_346 v (v W.Δ) 4 (X * X - W.c₄) < 1 := by
  intro hg
  have hidImpl : 3456 * W.Δ = (X * X - W.c₄) * (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) -
      432 * (Y * Y * (W.c₄ * X - W.c₆)) := by
    linear_combination 2 * W.c_relation + (W.c₄ * X - W.c₆) * hXY
  have h2 : v (2 : K) = 1 := hv2Impl
  have hLogIdentity_47 : v (432 : K) = 1 := by
    have := powEqOne_44 v hv2Impl hOneIdentity_14 4 3
    norm_num at this
    exact this
  have hLogIdentity_117 : v (3456 : K) = 1 := by
    have := powEqOne_44 v hv2Impl hOneIdentity_14 7 3
    norm_num at this
    exact this
  have hh : corollariesInProof_346 v (v W.Δ) 8
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) ≤ 1 := by
    refine subLeOne_5 v _ (subLeOne_5 v _ ?_ ?_) ?_
    · exact addLeOne_9 v _ (k := 4) (l := 4) hc₄ (addLeOne_9 v _ hX hX)
    · exact addLeOne_9 v _ (k := 6) (l := 2) hValueNeZero_19 hX
    · rw [mulIdentity_1571 v _ 8 h2]
      exact addLeOne_9 v _ (k := 4) (l := 4) hc₄ hc₄
  have hA : corollariesInProof_346 v (v W.Δ) 12 ((X * X - W.c₄) *
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄))) < 1 :=
    addLtOne_3 v _ (k := 4) (l := 8) hg hh
  have hB : corollariesInProof_346 v (v W.Δ) 12 (432 * (Y * Y * (W.c₄ * X - W.c₆))) < 1 := by
    rw [mulIdentity_1571 v _ 12 hLogIdentity_47]
    refine addLtOne_3 v _ (k := 6) (l := 6)
      (addLtOne_3 v _ (k := 3) (l := 3) hY hY.le) ?_
    exact subLeOne_5 v _ (addLeOne_9 v _ (k := 4) (l := 2) hc₄ hX) hValueNeZero_19
  have hC := subLtOne_10 v _ hA hB
  rw [← hidImpl, mulIdentity_1571 v _ 12 hLogIdentity_117, oneIdentity_461 v _ hD rfl] at hC
  exact lt_irrefl _ hC

end MvPolynomialPolynomialConstBallData

section Slope

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma oneStrictBound_71 (W : WeierstrassCurve K) (hv2Impl : v 2 = 1) (hOneIdentity_14 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : corollariesInProof_346 v (v W.Δ) 4 W.c₄ ≤ 1)
    (hValueNeZero_19 : corollariesInProof_346 v (v W.Δ) 6 W.c₆ ≤ 1) {X Y Λ : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : corollariesInProof_346 v (v W.Δ) 2 X ≤ 1)
    (hY : corollariesInProof_346 v (v W.Δ) 3 Y < 1) (hΛ : X * X - W.c₄ = 24 * Y * Λ) :
    1 < corollariesInProof_346 v (v W.Δ) 1 Λ := by
  have zModCastHom_3 : v (24 : K) = 1 := by
    have := powEqOne_44 v hv2Impl hOneIdentity_14 3 1
    norm_num at this
    exact this
  exact oneStrictBound_105 v _ (k := 3) (l := 1) hΛ
    (mulLtOne_13 v W hv2Impl hOneIdentity_14 hD hc₄ hValueNeZero_19 hXY hX hY)
    (by rw [mulIdentity_1571 v _ 3 zModCastHom_3]; exact hY)

private lemma oneLtCorollaries (W : WeierstrassCurve K) (hv2Impl : v 2 = 1) (hOneIdentity_14 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : corollariesInProof_346 v (v W.Δ) 4 W.c₄ ≤ 1)
    (hValueNeZero_19 : corollariesInProof_346 v (v W.Δ) 6 W.c₆ ≤ 1) {X₁ Y₁ X₂ Y₂ Λ : K}
    (hPowIdentity_30 : 432 * Y₁ ^ 2 = X₁ ^ 3 - 3 * W.c₄ * X₁ - 2 * W.c₆)
    (xInProof_14 : 432 * Y₂ ^ 2 = X₂ ^ 3 - 3 * W.c₄ * X₂ - 2 * W.c₆)
    (hX₁ : corollariesInProof_346 v (v W.Δ) 2 X₁ ≤ 1) (hX₂ : corollariesInProof_346 v (v W.Δ) 2 X₂ ≤ 1)
    (hX : corollariesInProof_346 v (v W.Δ) 2 (X₁ - X₂) < 1) (hY : corollariesInProof_346 v (v W.Δ) 3 (Y₁ - Y₂) < 1)
    (hNeInProof : X₁ ≠ X₂) (hΛ : 12 * (Y₁ + Y₂) = (X₁ - X₂) * Λ) :
    1 < corollariesInProof_346 v (v W.Δ) 1 Λ := by
  have h12 : v (12 : K) = 1 := by
    have := powEqOne_44 v hv2Impl hOneIdentity_14 2 1
    norm_num at this
    exact this
  have pointsInProof_13 : v (36 : K) = 1 := by
    have := powEqOne_44 v hv2Impl hOneIdentity_14 2 2
    norm_num at this
    exact this
  by_cases hCoeffMemExpBound_2 : corollariesInProof_346 v (v W.Δ) 3 Y₁ < 1
  · have hN : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ = 36 * (Y₁ - Y₂) * Λ := by
      refine mul_left_cancel₀ (sub_ne_zero.2 hNeInProof) ?_
      linear_combination xInProof_14 - hPowIdentity_30 + 36 * (Y₁ - Y₂) * hΛ
    have hsplit : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ =
        3 * (X₁ * X₁ - W.c₄) + (X₂ - X₁) * (X₂ + 2 * X₁) := by ring
    have hA : ¬corollariesInProof_346 v (v W.Δ) 4 (3 * (X₁ * X₁ - W.c₄)) < 1 := by
      rw [mulIdentity_1571 v _ 4 hOneIdentity_14]
      exact mulLtOne_13 v W hv2Impl hOneIdentity_14 hD hc₄ hValueNeZero_19 hPowIdentity_30 hX₁ hCoeffMemExpBound_2
    have hB : corollariesInProof_346 v (v W.Δ) 4 ((X₂ - X₁) * (X₂ + 2 * X₁)) < 1 := by
      refine addLtOne_3 v _ (k := 2) (l := 2) ?_ ?_
      · rw [← neg_sub, valuationMapNegEq_12]
        exact hX
      · exact addLeOne_6 v _ hX₂ (by rw [mulIdentity_1571 v _ 2 hv2Impl]; exact hX₁)
    have hCorollariesEqBy_2 : ¬corollariesInProof_346 v (v W.Δ) 4 (X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄) < 1 := by
      rw [hsplit, addIdentity_1226 v _ 4 (hB.trans_le (not_lt.mp hA))]
      exact hA
    exact oneStrictBound_105 v _ (k := 3) (l := 1) hN hCorollariesEqBy_2
      (by rw [mulIdentity_1571 v _ 3 pointsInProof_13]; exact hY)
  · have hsum : Y₁ + Y₂ = 2 * Y₁ + -(Y₁ - Y₂) := by ring
    have hbig : ¬corollariesInProof_346 v (v W.Δ) 3 (12 * (Y₁ + Y₂)) < 1 := by
      rw [mulIdentity_1571 v _ 3 h12, hsum, addIdentity_1226           v _ 3, mulIdentity_1571 v _ 3 hv2Impl]
      · exact hCoeffMemExpBound_2
      · rw [valuationMapNegEq_12, mulIdentity_1571 v _ 3 hv2Impl]
        exact hY.trans_le (not_lt.mp hCoeffMemExpBound_2)
    exact oneStrictBound_105 v _ (k := 2) (l :=                 1) hΛ hbig hX

end Slope

section NumberFieldSmoothCurveCondition_8

variable {K Γ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

private lemma oneLtToAffine (W : WeierstrassCurve K) (hv2Impl : v 2 = 1) (hOneIdentity_14 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : corollariesInProof_346 v (v W.Δ) 4 W.c₄ ≤ 1)
    (hValueNeZero_19 : corollariesInProof_346 v (v W.Δ) 6 W.c₆ ≤ 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hX₁ : corollariesInProof_346 v (v W.Δ) 2 (12 * x₁ + W.b₂) ≤ 1)
    (hX₂ : corollariesInProof_346 v (v W.Δ) 2 (12 * x₂ + W.b₂) ≤ 1)
    (hX : corollariesInProof_346 v (v W.Δ) 2 (12 * (x₁ - x₂)) < 1)
    (hY : corollariesInProof_346 v (v W.Δ) 3 (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) < 1)
    (hNeInProof : ¬(x₁ = x₂ ∧ y₁ = y₂)) :
    1 < corollariesInProof_346 v (v W.Δ) 2
      (12 * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) +
        W.b₂) := by
  have h12 : v (12 : K) = 1 := by
    have := powEqOne_44 v hv2Impl hOneIdentity_14 2 1
    norm_num at this
    exact this
  suffices hΛ : 1 < corollariesInProof_346 v (v W.Δ) 1
      (2 * W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) + W.a₁) by
    set ℓ := W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)
    have hsum : 12 * W.toAffine.addX x₁ x₂ ℓ + W.b₂ =
        3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁)) + -((12 * x₁ + W.b₂) + (12 * x₂ + W.b₂)) := by
      simp only [Affine.addX, b₂]
      ring
    have hsq := addEqMul_86 v (v W.Δ) 1 1 (2 * ℓ + W.a₁) (2 * ℓ + W.a₁)
    norm_num only at hsq
    have hbig : 1 < corollariesInProof_346 v (v W.Δ) 2 (3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁))) := by
      rw [mulIdentity_1571 v _ 2 hOneIdentity_14, hsq]
      exact hΛ.trans_le (le_mul_of_one_le_right' hΛ.le)
    rw [hsum, addIdentity_1226 v _ 2]
    · exact hbig
    · rw [valuationMapNegEq_12]
      exact (addLeOne_6 v _ hX₁ hX₂).trans_lt hbig
  have hS₁ := powIdentity_292 h₁
  have hS₂ := powIdentity_292 h₂
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ y₂ := fun hy => hNeInProof ⟨hx, hy⟩
    have hy' : y₁ = W.toAffine.negY x₂ y₂ := (Affine.Y_eq_of_X_eq h₁ h₂ hx).resolve_left hy
    have hCoeffMemExpBound_2 : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY] at hy'
      linear_combination h0 - hy' - W.a₁ * hx
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
      simp only [Affine.negY]
      intro h0
      exact hCoeffMemExpBound_2 (by linear_combination h0)
    have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (y₁ - W.toAffine.negY x₁ y₁) =
        3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
      rw [Affine.slope_of_Y_ne hx (by rwa [Affine.negY_negY])]
      exact div_mul_cancel₀ _ hden
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ hy'
    refine oneStrictBound_71 v W hv2Impl hOneIdentity_14 hD hc₄ hValueNeZero_19 hS₁ hX₁ ?_ ?_
    · have hOneIdentity_12 : 2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) = 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
        linear_combination (-2) * hy' - W.a₁ * hx
      rw [hOneIdentity_12, mulIdentity_1571 v _ 3 hv2Impl] at hY
      exact hY
    · simp only [b₂, b₄, c₄]
      linear_combination (-48) * hℓ
  · have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (x₁ - x₂) =
        y₁ - W.toAffine.negY x₂ y₂ := by
      rw [Affine.slope_of_X_ne hx]
      exact div_mul_cancel₀ _ (sub_ne_zero.2 hx)
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ
    have hne' : 12 * x₁ + W.b₂ ≠ 12 * x₂ + W.b₂ := by
      intro h0
      have hValuationIdentity_11 : (12 : K) ≠ 0 := fun h => by simp [h] at h12
      exact hx (mul_left_cancel₀ hValuationIdentity_11 (by linear_combination h0))
    have hDerivativeIdentity_3 : 12 * x₁ + W.b₂ - (12 * x₂ + W.b₂) = 12 * (x₁ - x₂) := by ring
    have differentiableOnBall_3 : 2 * y₁ + W.a₁ * x₁ + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃) =
        2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) := by ring
    refine oneLtCorollaries v W hv2Impl hOneIdentity_14 hD hc₄ hValueNeZero_19 hS₁ hS₂ hX₁ hX₂ (by rwa [hDerivativeIdentity_3])
      (by rwa [differentiableOnBall_3]) hne' ?_
    linear_combination (-24) * hℓ

end NumberFieldSmoothCurveCondition_8

private theorem valuationValuation_9 (hI : NumberFieldWeierstrassCurveCondition_20) :
    NumberFieldWeierstrassCurveCondition_21 := by
  intro L _ _ W w p x₁ y₁ x₂ y₂ h₁ h₂ hΔ hp valuationInProof_87 hc₄ hP₁ hP₂ hX hY
  classical
  by_contra hNeInProof
  have hD : w.valuation L W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
  have hValuationEqValuationLeOne_2 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (6 : 𝓞 L)
  have hpleImpl : w.valuation L (p : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (p : 𝓞 L)
  have hEquivEqBy : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (2 : 𝓞 L)
  have hValuationEqValuationLeOne : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (3 : 𝓞 L)
  have h6Impl : w.valuation L (6 : L) = 1 :=
    bEqOne hValuationEqValuationLeOne_2 hpleImpl (by rw [← map_mul]; exact valuationInProof_87)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, h6Impl]
  have hv2Impl : w.valuation L (2 : L) = 1 := bEqOne hEquivEqBy hValuationEqValuationLeOne h23
  have hOneIdentity_14 : w.valuation L (3 : L) = 1 :=
    bEqOne hValuationEqValuationLeOne hEquivEqBy (by rw [mul_comm]; exact h23)
  have h1728 : w.valuation L (1728 : L) = 1 := by
    have := powEqOne_44 (w.valuation L) hv2Impl hOneIdentity_14 6 3
    norm_num at this
    exact this
  have hMaxIdentity_2 : corollariesInProof_346 (w.valuation L) (w.valuation L W.Δ) 4 W.c₄ ≤ 1 :=
    oneBound_249 _ _ (n := 3) (e := 4) (m := 1) rfl rfl hD (by rwa [pow_one])
  have hValuationEqBy_8 : corollariesInProof_346 (w.valuation L) (w.valuation L W.Δ) 6 W.c₆ ≤ 1 := by
    refine oneBound_249 _ _ (n := 2) (e := 6) (m := 1) rfl rfl hD ?_
    rw [pow_one, show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ by linear_combination W.c_relation]
    refine (Valuation.map_sub _ _ _).trans (max_le hc₄ ?_)
    rw [map_mul, h1728, one_mul]
  obtain ⟨hX₁, -⟩ := hI L W w p x₁ y₁ h₁ hΔ hp valuationInProof_87 hc₄ hP₁
  obtain ⟨hX₂, -⟩ := hI L W w p x₂ y₂ h₂ hΔ hp valuationInProof_87 hc₄ hP₂
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ (W.toAffine.negY x₂ y₂)) := by
    rwa [Affine.negY_negY]
  have hQ : p • (Affine.Point.some x₁ y₁ h₁ + -Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) =
      0 := by
    rw [smul_add, smul_neg, hP₁, hP₂, neg_zero, add_zero]
  rw [Affine.Point.neg_some, Affine.Point.add_some hxy] at hQ
  obtain ⟨hX₃, -⟩ := hI L W w p _ _ _ hΔ hp valuationInProof_87 hc₄ hQ
  refine (not_lt.mpr hX₃) (dLtPow _ _ hD ?_)
  exact oneLtToAffine (w.valuation L) W hv2Impl hOneIdentity_14 hD hMaxIdentity_2 hValuationEqBy_8 h₁.1 h₂.1
    (oneBound_249 _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (oneBound_249 _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (oneStrictBound_54 _ _ (n := 6) (e := 2) (m := 1) rfl rfl two_ne_zero hD
      (by rwa [pow_one]))
    (oneStrictBound_54 _ _ (n := 4) (e := 3) (m := 1) rfl rfl three_ne_zero hD
      (by rwa [pow_one])) hNeInProof

theorem valuationValuation : NumberFieldWeierstrassCurveCondition_21 :=
  valuationValuation_9 absoluteValueHfdef

end Corollaries
