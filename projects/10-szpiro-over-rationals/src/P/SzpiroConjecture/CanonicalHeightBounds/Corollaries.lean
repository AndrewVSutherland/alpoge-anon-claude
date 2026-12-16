module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F]

private lemma weierstrassCurveToAffine_4 {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) {x y : F}
    (h : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Nonsingular x y) :
    (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  subst ha hb
  rw [nonsingular_iff, equation_iff] at h ⊢
  dsimp only at h ⊢
  refine ⟨by linear_combination u ^ 6 * h.1, h.2.imp (fun h' e => h' ?_) (fun h' e => h' ?_)⟩
  · have h4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
    apply mul_left_cancel₀ h4
    linear_combination e
  · have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
    apply mul_left_cancel₀ h3
    linear_combination e

private def weierstrassCurveToAffine_3 {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Point →
      (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (weierstrassCurveToAffine_4 hu ha hb h)

private lemma weierstrassCurveIdentity_5 [DecidableEq F] {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) (x₁ x₂ y₁ y₂ : F) :
    (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.slope (u ^ 2 * x₁) (u ^ 2 * x₂)
        (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.slope x₁ x₂ y₁ y₂ := by
  subst ha hb
  have h2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hx : u ^ 2 * x₁ = u ^ 2 * x₂ ↔ x₁ = x₂ := mul_right_inj' h2
  have hy (z : F) : u ^ 3 * y₁ = -(u ^ 3 * z) ↔ y₁ = -z := by
    rw [← mul_neg]; exact mul_right_inj' h3
  simp only [Affine.slope, negY, hx]
  simp only [zero_mul, sub_zero, mul_zero, add_zero, hy]
  split_ifs with h₁ h₂
  · simp
  · by_cases hNeInProof : y₁ - -y₁ = 0
    · have hne' : u ^ 3 * y₁ - -(u ^ 3 * y₁) = 0 := by linear_combination u ^ 3 * hNeInProof
      simp [hNeInProof, hne']
    · have hne' : u ^ 3 * y₁ - -(u ^ 3 * y₁) ≠ 0 := by
        rw [show u ^ 3 * y₁ - -(u ^ 3 * y₁) = u ^ 3 * (y₁ - -y₁) by ring]
        exact mul_ne_zero h3 hNeInProof
      field_simp
  · have hNeInProof : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h₁
    have hne' : u ^ 2 * x₁ - u ^ 2 * x₂ ≠ 0 := by
      rw [← mul_sub]; exact mul_ne_zero h2 hNeInProof
    field_simp

private lemma addIdentity_359 [DecidableEq F] {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) (P Q : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Point) :
    weierstrassCurveToAffine_3 hu ha hb (P + Q) = weierstrassCurveToAffine_3 hu ha hb P + weierstrassCurveToAffine_3 hu ha hb Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rfl
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  have h2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hx : u ^ 2 * x₁ = u ^ 2 * x₂ ↔ x₁ = x₂ := mul_right_inj' h2
  have hy : u ^ 3 * y₁ =
      (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) ↔
        y₁ = (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.negY x₂ y₂ := by
    simp only [negY, zero_mul, sub_zero]
    rw [← mul_neg]; exact mul_right_inj' h3
  by_cases hxy :
      x₁ = x₂ ∧ y₁ = (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Point.add_of_Y_eq (hx.mpr hxy.1) (hy.mpr hxy.2)).symm
  · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
        u ^ 3 * y₁ =
          (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
      rwa [hx, hy]
    rw [Point.add_some hxy]
    change _ = Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) (weierstrassCurveToAffine_4 hu ha hb h₁) +
      Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) (weierstrassCurveToAffine_4 hu ha hb h₂)
    rw [Point.add_some hxy']
    simp only [weierstrassCurveToAffine_3, Point.some.injEq]
    rw [weierstrassCurveIdentity_5 hu ha hb]
    subst ha hb
    simp only [addX, addY, negY, negAddY]
    constructor <;> ring

private lemma invNeZeroEqP {u a b a' b' : F} (hu : u ≠ 0) (ha : a' = u ^ 4 * a)
    (hb : b' = u ^ 6 * b) (ha' : a = u⁻¹ ^ 4 * a') (hb' : b = u⁻¹ ^ 6 * b')
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Point) :
    weierstrassCurveToAffine_3 (inv_ne_zero hu) ha' hb' (weierstrassCurveToAffine_3 hu ha hb P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [weierstrassCurveToAffine_3, Point.some.injEq]
    constructor <;> field_simp

private noncomputable def weierstrassCurveToAffine_2 [DecidableEq F] {u a b a' b' : F} (hu : u ≠ 0)
    (ha : a' = u ^ 4 * a) (hb : b' = u ^ 6 * b) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve F).toAffine.Point ≃+
      (⟨0, 0, 0, a', b'⟩ : WeierstrassCurve F).toAffine.Point where
  toFun := weierstrassCurveToAffine_3 hu ha hb
  invFun := weierstrassCurveToAffine_3 (inv_ne_zero hu) (by subst ha; field_simp) (by subst hb; field_simp)
  left_inv := invNeZeroEqP hu ha hb _ _
  right_inv := by
    intro P
    have := invNeZeroEqP (inv_ne_zero hu) (a := a') (b := b') (a' := a) (b' := b)
      (by subst ha; field_simp) (by subst hb; field_simp) (by rw [inv_inv]; exact ha)
      (by rw [inv_inv]; exact hb) P
    simpa only [inv_inv] using this
  map_add' := addIdentity_359 hu ha hb

theorem corollariesInProof_126 : CorollariesCondition_49 := by
  intro A B u hu _
  exact ⟨weierstrassCurveToAffine_2 (F := ℚ) (u := (u : ℚ)) (a := (A : ℚ)) (b := (B : ℚ))
    (a' := ((u ^ 4 * A : ℤ) : ℚ)) (b' := ((u ^ 6 * B : ℤ) : ℚ)) (by exact_mod_cast hu)
    (by push_cast; ring) (by push_cast; ring)⟩

end Corollaries
