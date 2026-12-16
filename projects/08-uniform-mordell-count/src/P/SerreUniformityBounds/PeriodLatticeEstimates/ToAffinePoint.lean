module

public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition3

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3

open WeierstrassCurve
open scoped Classical

namespace CorollariesCondition_146

variable {K : Type} [Field K]

lemma weierstrassCurveToAffine_4 {c₄ c₆ t x y : K} (ht : t ≠ 0)
    (h : (weierstrassCurve c₄ c₆).toAffine.Nonsingular x y) :
    (weierstrassCurve (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Nonsingular (t ^ 2 * x) (t ^ 3 * y) := by
  rw [Affine.nonsingular_iff] at h ⊢
  obtain ⟨he, hd⟩ := h
  rw [Affine.equation_iff] at he ⊢
  simp only [weierstrassCurve] at he hd ⊢
  refine ⟨by linear_combination t ^ 6 * he, ?_⟩
  rcases hd with hd | hd
  · left
    intro h'
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 4 ht)
    linear_combination h'
  · right
    intro h'
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    linear_combination h'

lemma weierstrassCurveIdentity_5 {c₄ c₆ t x₁ x₂ y₁ y₂ : K} (ht : t ≠ 0) :
    (weierstrassCurve (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.slope (t ^ 2 * x₁) (t ^ 2 * x₂) (t ^ 3 * y₁)
      (t ^ 3 * y₂) = t * (weierstrassCurve c₄ c₆).toAffine.slope x₁ x₂ y₁ y₂ := by
  have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have h3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
  by_cases hx : x₁ = x₂
  · have hx' : t ^ 2 * x₁ = t ^ 2 * x₂ := by rw [hx]
    by_cases hy : y₁ = (weierstrassCurve c₄ c₆).toAffine.negY x₂ y₂
    · have hy' : t ^ 3 * y₁ =
          (weierstrassCurve (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂) := by
        rw [hy]; simp only [Affine.negY, weierstrassCurve]; ring
      rw [Affine.slope_of_Y_eq hx' hy', Affine.slope_of_Y_eq hx hy, mul_zero]
    · have hy' : t ^ 3 * y₁ ≠
          (weierstrassCurve (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂) := by
        intro h
        refine hy (mul_left_cancel₀ h3 ?_)
        simp only [Affine.negY, weierstrassCurve] at   h ⊢
        linear_combination h
      rw [Affine.slope_of_Y_ne hx' hy', Affine.slope_of_Y_ne hx hy]
      simp only [Affine.negY, weierstrassCurve]
      rw [show 3 * (t ^ 2 * x₁) ^ 2 + 2 * 0 * (t ^ 2 * x₁) + -27 * (c₄ * t ^ 4) - 0 * (t ^ 3 * y₁) =
          t ^ 3 * (t * (3 * x₁ ^ 2 + 2 * 0 * x₁ + -27 * c₄ - 0 * y₁)) by ring,
        show t ^ 3 * y₁ - (-(t ^ 3 * y₁) - 0 * (t ^ 2 * x₁) - 0) =
          t ^ 3 * (y₁ - (-y₁ - 0 * x₁ - 0)) by ring, mul_div_mul_left _ _ h3, mul_div_assoc]
  · have hx' : t ^ 2 * x₁ ≠ t ^ 2 * x₂ := fun h => hx (mul_left_cancel₀ h2 h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx,
      show t ^ 3 * y₁ - t ^ 3 * y₂ = t ^ 2 * (t * (y₁ - y₂)) by ring,
      show t ^ 2 * x₁ - t ^ 2 * x₂ = t ^ 2 * (x₁ - x₂) by ring, mul_div_mul_left _ _ h2, mul_div_assoc]

noncomputable def weierstrassCurveToAffine_3 (c₄ c₆ : K) {t : K} (ht : t ≠ 0) :
    (weierstrassCurve c₄ c₆).toAffine.Point → (weierstrassCurve (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (t ^ 2 * x) (t ^ 3 * y) (weierstrassCurveToAffine_4 ht h)

lemma addIdentity_359 (c₄ c₆ : K) {t : K} (ht : t ≠ 0) (P Q : (weierstrassCurve c₄ c₆).toAffine.Point) :
    weierstrassCurveToAffine_3 c₄ c₆ ht (P + Q) = weierstrassCurveToAffine_3 c₄ c₆ ht P + weierstrassCurveToAffine_3 c₄ c₆ ht Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  · have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have h3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrassCurve c₄ c₆).toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      simp only [weierstrassCurveToAffine_3]
      rw [Affine.Point.add_of_Y_eq (by rw [hxy.1]) (by
        rw [hxy.2]; simp only [Affine.negY, weierstrassCurve]; ring)]
      rfl
    · rw [Affine.Point.add_some hxy]
      have hxy' : ¬(t ^ 2 * x₁ = t ^ 2 * x₂ ∧
          t ^ 3 * y₁ = (weierstrassCurve (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂)) := by
        rintro ⟨hx, hy⟩
        refine hxy ⟨mul_left_cancel₀ h2 hx, mul_left_cancel₀ h3 ?_⟩
        simp only [Affine.negY, weierstrassCurve] at hy ⊢
        linear_combination hy
      simp only [weierstrassCurveToAffine_3]
      rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, weierstrassCurveIdentity_5 ht]
      simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, weierstrassCurve]
      constructor <;> ring

noncomputable def toAffinePoint_24 (c₄ c₆ : K) {t : K} (ht : t ≠ 0) :
    (weierstrassCurve c₄ c₆).toAffine.Point →+ (weierstrassCurve (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Point :=
  AddMonoidHom.mk' (weierstrassCurveToAffine_3 c₄ c₆ ht) (addIdentity_359 c₄ c₆ ht)

lemma oneBound_109 {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v) (n : ℕ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hvImpl

lemma powLeOne_20 (hT : AbsoluteValueWeierstrassCurve_2) {v : AbsoluteValue K ℝ}
    (hvImpl : IsNonarchimedean v) {a b x y : K} {m : ℕ} (h : (weierstrassCurve a b).toAffine.Nonsingular x y)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hP : m • (.some x y h : (weierstrassCurve a b).toAffine.Point) = 0) :
    v ((m : K) ^ 2 * x) ≤ 1 := by
  have memComplSingletonIff_3 : v (27 : K) ≤ 1 := by exact_mod_cast oneBound_109 hvImpl 27
  have hLogEqLogLeSubOneOfPos : v (54 : K) ≤ 1 := by exact_mod_cast oneBound_109 hvImpl 54
  refine hT K v (weierstrassCurve a b) m x y h hvImpl ?_ ?_ ?_ ?_ ?_ hP <;>
    simp only [weierstrassCurve, map_zero, zero_le_one, map_mul, AbsoluteValue.map_neg]
  · nlinarith [v.nonneg (27 : K), v.nonneg a]
  · nlinarith [v.nonneg (54 : K), v.nonneg b]

end CorollariesCondition_146

open CorollariesCondition_146 in
theorem linearCombinationOneBound : CorollariesCondition_146 := by
  intro hT K _ v c₄ c₆ x y m h hvImpl hc _ hP
  have hsq : c₆ ^ 2 = c₄ ^ 3 + -1728 := by linear_combination -hc
  have h1728 : v (1728 : K) ≤ 1 := by exact_mod_cast oneBound_109 hvImpl 1728
  by_cases hc4Impl : v c₄ ≤ 1
  · have hc6Impl : v c₆ ≤ 1 := by
      have h6Impl : v c₆ ^ 2 ≤ 1 := by
        rw [← map_pow, hsq]
        refine (hvImpl _ _).trans (max_le ?_ ?_)
        · rw [map_pow]; exact pow_le_one₀ (v.nonneg _) hc4Impl
        · rwa [AbsoluteValue.map_neg]
      nlinarith [v.nonneg c₆]
    exact (powLeOne_20 hT hvImpl h hc4Impl hc6Impl hP).trans (le_max_left _ _)
  · replace hc4Impl := lt_of_not_ge hc4Impl
    set a := v c₄ with ha
    have hValuationEqOne_2 : v c₆ ^ 2 = a ^ 3 := by
      rw [← map_pow, hsq, ← map_pow]
      refine IsNonarchimedean.add_eq_left_of_lt (fun z => AbsoluteValue.map_neg v z) ?_ hvImpl
      rw [AbsoluteValue.map_neg, map_pow]
      exact h1728.trans_lt (one_lt_pow₀ hc4Impl (by norm_num))
    set b := v c₆ with hb
    have ha0 : 0 < a := zero_lt_one.trans hc4Impl
    have hb1 : 1 ≤ b := by nlinarith [v.nonneg c₆, one_lt_pow₀ hc4Impl (n := 3) (by norm_num)]
    have hMapZeroDistinct_13 : c₄ ≠ 0 := fun h0 => by rw [h0, map_zero] at ha; linarith
    have hMapZeroDistinct_16 : c₆ ≠ 0 := fun h0 => by rw [h0, map_zero] at hb; linarith
    have ht : c₄ / c₆ ≠ 0 := div_ne_zero hMapZeroDistinct_13 hMapZeroDistinct_16
    have hvt : v (c₄ / c₆) ^ 2 = a⁻¹ := by
      rw [map_div₀, div_pow, hValuationEqOne_2, ← ha]
      field_simp
    have hP' : m • (.some _ _ (weierstrassCurveToAffine_4 ht h) :
        (weierstrassCurve (c₄ * (c₄ / c₆) ^ 4) (c₆ * (c₄ / c₆) ^ 6)).toAffine.Point) = 0 := by
      have := map_nsmul (toAffinePoint_24 c₄ c₆ ht) m (.some x y h)
      rw [hP, map_zero] at this
      exact this.symm
    have hA : v (c₄ * (c₄ / c₆) ^ 4) ≤ 1 := by
      rw [map_mul, map_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hvt, ← ha]
      rw [show a * (a⁻¹) ^ 2 = a⁻¹ by field_simp]
      exact inv_le_one_of_one_le₀ hc4Impl.le
    have hB : v (c₆ * (c₄ / c₆) ^ 6) ≤ 1 := by
      rw [map_mul, map_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hvt, ← hb]
      have : b * (a⁻¹) ^ 3 = b⁻¹ := by
        field_simp
        nlinarith [hValuationEqOne_2]
      rw [this]
      exact inv_le_one_of_one_le₀ hb1
    have key := powLeOne_20 hT hvImpl (weierstrassCurveToAffine_4 ht h) hA hB hP'
    rw [show ((m : K) ^ 2 * ((c₄ / c₆) ^ 2 * x)) = ((m : K) ^ 2 * x) * (c₄ / c₆) ^ 2 by ring,
      map_mul, map_pow, hvt] at key
    refine le_trans ?_ (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right key ha0.le
    rwa [mul_assoc, inv_mul_cancel₀ ha0.ne', mul_one, one_mul] at this

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3
