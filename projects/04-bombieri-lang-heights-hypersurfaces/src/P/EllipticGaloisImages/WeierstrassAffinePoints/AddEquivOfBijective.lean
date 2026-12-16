module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.WeierstrassCurveToAffine

public section

namespace Corollaries

open WeierstrassCurve Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (C : VariableChange K)

private def corollariesInProof_529 (x : K) : K :=
  (C.u : K) ^ 2 * x + C.r

private def corollariesInProof_461 (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

private lemma corollariesIff {x₁ x₂ : K} : corollariesInProof_529 C x₁ = corollariesInProof_529 C x₂ ↔ x₁ = x₂ := by
  simp [corollariesInProof_529]

private lemma corollariesIff_2 {x y₁ y₂ : K} : corollariesInProof_461 C x y₁ = corollariesInProof_461 C x y₂ ↔ y₁ = y₂ := by
  simp [corollariesInProof_461]

private lemma toAffineIff_5 (x y : K) :
    W.toAffine.Equation (corollariesInProof_529 C x) (corollariesInProof_461 C x y) ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  convert (mul_eq_zero_iff_left (pow_ne_zero 6 hu)) using 2
  simp only [corollariesInProof_529, corollariesInProof_461, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma toAffineIff_7 (x y : K) :
    W.toAffine.Nonsingular (corollariesInProof_529 C x) (corollariesInProof_461 C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hY : 2 * corollariesInProof_461 C x y + W.a₁ * corollariesInProof_529 C x + W.a₃ =
      (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [corollariesInProof_529, corollariesInProof_461, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hX : W.a₁ * corollariesInProof_461 C x y - (3 * corollariesInProof_529 C x ^ 2 + 2 * W.a₂ * corollariesInProof_529 C x + W.a₄) =
      (C.u : K) ^ 4 * ((C • W).toAffine.a₁ * y -
        (3 * x ^ 2 + 2 * (C • W).toAffine.a₂ * x + (C • W).toAffine.a₄)) -
        C.s * (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [corollariesInProof_529, corollariesInProof_461, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [nonsingular_iff', nonsingular_iff', toAffineIff_5, hX, hY]
  refine and_congr_right' ?_
  simp only [ne_eq, ← not_and_or, not_iff_not]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hB := (mul_eq_zero.1 h₂).resolve_left (pow_ne_zero 3 hu)
    rw [hB, mul_zero, sub_zero] at h₁
    exact ⟨(mul_eq_zero.1 h₁).resolve_left (pow_ne_zero 4 hu), hB⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private lemma toAffineIdentity_23 (x y : K) :
    W.toAffine.negY (corollariesInProof_529 C x) (corollariesInProof_461 C x y) = corollariesInProof_461 C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [negY, corollariesInProof_529, corollariesInProof_461, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma toAffineIdentity_17 [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (corollariesInProof_529 C x₁) (corollariesInProof_529 C x₂) (corollariesInProof_461 C x₁ y₁) (corollariesInProof_461 C x₂ y₂) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := hx
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hd : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hD : corollariesInProof_461 C x₁ y₁ - corollariesInProof_461 C x₁ ((C • W).toAffine.negY x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      simp only [corollariesInProof_461]
      ring
    rw [slope_of_Y_ne rfl (by rwa [toAffineIdentity_23, Ne, corollariesIff_2]), slope_of_Y_ne rfl hy,
      toAffineIdentity_23, hD, mul_div_assoc', div_add' _ _ _ hd,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hu) hd) hd]
    simp only [negY, corollariesInProof_529, corollariesInProof_461, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hX : corollariesInProof_529 C x₁ ≠ corollariesInProof_529 C x₂ := by rwa [Ne, corollariesIff]
    have hsub : corollariesInProof_529 C x₁ - corollariesInProof_529 C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
      simp only [corollariesInProof_529]
      ring
    have := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx, hsub]
    simp only [corollariesInProof_461]
    field_simp
    ring

private lemma toAffineIdentity_19 (x₁ x₂ ℓ : K) :
    W.toAffine.addX (corollariesInProof_529 C x₁) (corollariesInProof_529 C x₂) (C.u * ℓ + C.s) =
      corollariesInProof_529 C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addX, corollariesInProof_529, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma toAffineIdentity_27 (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (corollariesInProof_529 C x₁) (corollariesInProof_529 C x₂) (corollariesInProof_461 C x₁ y₁) (C.u * ℓ + C.s) =
      corollariesInProof_461 C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addY, negAddY, negY, addX, corollariesInProof_529, corollariesInProof_461, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

private def toAffinePoint_16 : (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some x y h => .some (corollariesInProof_529 C x) (corollariesInProof_461 C x y) ((toAffineIff_7 W C x y).2 h)

private def toAffinePoint_14 [DecidableEq K] : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := toAffinePoint_16 W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl rfl]
      exact (Point.add_of_Y_eq rfl (toAffineIdentity_23 W C x₁ y₂).symm).symm
    · have hxy' : ¬(corollariesInProof_529 C x₁ = corollariesInProof_529 C x₂ ∧
          corollariesInProof_461 C x₁ y₁ = W.toAffine.negY (corollariesInProof_529 C x₂) (corollariesInProof_461 C x₂ y₂)) := by
        rintro ⟨hX, hY⟩
        rw [corollariesIff] at hX
        subst hX
        rw [toAffineIdentity_23, corollariesIff_2] at hY
        exact hxy ⟨rfl, hY⟩
      rw [Point.add_some hxy]
      simp only [toAffinePoint_16]
      rw [Point.add_some hxy']
      simp only [toAffineIdentity_17 W C h₁.1 h₂.1 hxy, toAffineIdentity_19, toAffineIdentity_27]

private lemma injectiveInProof_37 : Function.Injective (toAffinePoint_16 W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals contradiction
  · rfl
  · simp only [toAffinePoint_16, Point.some.injEq, corollariesIff] at h
    obtain ⟨rfl, h⟩ := h
    rw [corollariesIff_2] at h
    subst h
    rfl

private lemma surjectiveInProof_29 : Function.Surjective (toAffinePoint_16 W C) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  set x' := (x - C.r) / (C.u : K) ^ 2
  set y' := (y - C.s * (x - C.r) - C.t) / (C.u : K) ^ 3
  have hX : corollariesInProof_529 C x' = x := by
    simp only [corollariesInProof_529, x']
    field_simp
    ring
  have hY : corollariesInProof_461 C x' y' = y := by
    simp only [corollariesInProof_461, x', y']
    field_simp
    ring
  refine ⟨.some x' y' ((toAffineIff_7 W C x' y').1 (by rwa [hX, hY])), ?_⟩
  simp only [toAffinePoint_16, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem addEquivOfBijective : WeierstrassCurveVariableChange := by
  intro K _ W C
  classical
  refine ⟨AddEquiv.ofBijective (toAffinePoint_14 W C) ⟨injectiveInProof_37 W C, surjectiveInProof_29 W C⟩, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hP
  · exact absurd rfl hP
  · rfl

end Corollaries
