module

public import P.SzpiroConjecture.CanonicalHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def corollariesInProof_123 (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def corollariesInProof_148 (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma toAffineIdentity_4 (x y : F) :
    (C • W).toAffine.polynomial.evalEval (corollariesInProof_123 C x) (corollariesInProof_148 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, corollariesInProof_123, corollariesInProof_148]
  ring

private lemma toAffineIdentity_2 (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (corollariesInProof_123 C x) (corollariesInProof_148 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
    corollariesInProof_123, corollariesInProof_148]
  ring

private lemma toAffineIdentity_3 (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (corollariesInProof_123 C x) (corollariesInProof_148 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, corollariesInProof_123, corollariesInProof_148]
  ring

private lemma toAffineIff_2 (x y : F) :
    (C • W).toAffine.Equation (corollariesInProof_123 C x) (corollariesInProof_148 C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, toAffineIdentity_4, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma toAffineIff (x y : F) :
    (C • W).toAffine.Nonsingular (corollariesInProof_123 C x) (corollariesInProof_148 C x y) ↔
      W.toAffine.Nonsingular x y := by
  have hvImpl : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, toAffineIff_2,
    toAffineIdentity_2, toAffineIdentity_3]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ hvImpl) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hvImpl) hY)

private lemma mulLeftCancelPowNeZeroEq {x₁ x₂ : F}
    (h : corollariesInProof_123 C x₁ = corollariesInProof_123 C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma mulLeftCancelPowNeZeroEq_2 {x y₁ y₂ : F}
    (h : corollariesInProof_148 C x y₁ = corollariesInProof_148 C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma toAffineIdentity_9 (x y : F) :
    (C • W).toAffine.negY (corollariesInProof_123 C x) (corollariesInProof_148 C x y) =
      corollariesInProof_148 C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, corollariesInProof_123, corollariesInProof_148]
  ring

private lemma toAffineIdentity_5 [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (corollariesInProof_123 C x₁) (corollariesInProof_123 C x₂)
        (corollariesInProof_148 C x₁ y₁) (corollariesInProof_148 C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hvImpl : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : corollariesInProof_148 C x₁ y₁ ≠
        (C • W).toAffine.negY (corollariesInProof_123 C x₁) (corollariesInProof_148 C x₁ y₁) := by
      rw [toAffineIdentity_9]
      exact fun h ↦ hy (mulLeftCancelPowNeZeroEq_2 C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, toAffineIdentity_9]
    have hden : corollariesInProof_148 C x₁ y₁ - corollariesInProof_148 C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [corollariesInProof_148]
      ring
    have hnum : 3 * corollariesInProof_123 C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * corollariesInProof_123 C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * corollariesInProof_148 C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        corollariesInProof_123, corollariesInProof_148]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : corollariesInProof_123 C x₁ ≠ corollariesInProof_123 C x₂ :=
      fun h ↦ hx (mulLeftCancelPowNeZeroEq C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : corollariesInProof_123 C x₁ - corollariesInProof_123 C x₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [corollariesInProof_123]
      ring
    have hnum : corollariesInProof_148 C x₁ y₁ - corollariesInProof_148 C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [corollariesInProof_148]
      ring
    rw [hden, hnum]
    field_simp

private lemma toAffineIdentity_7 (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (corollariesInProof_123 C x₁) (corollariesInProof_123 C x₂)
        (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      corollariesInProof_123 C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, corollariesInProof_123]
  ring

private lemma toAffineIdentity_10 (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (corollariesInProof_123 C x₁) (corollariesInProof_123 C x₂)
        (corollariesInProof_148 C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      corollariesInProof_148 C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, corollariesInProof_123, corollariesInProof_148]
  ring

private def toAffinePoint_31 : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((toAffineIff W C x y).mpr h)

private lemma addIdentity_351 [DecidableEq F] (P Q : W.toAffine.Point) :
    toAffinePoint_31 W C (P + Q) = toAffinePoint_31 W C P + toAffinePoint_31 W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · show toAffinePoint_31 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (corollariesInProof_123 C) hxy.1) ?_).symm
    rw [toAffineIdentity_9, hxy.2, hxy.1]
  · have hxy' : ¬(corollariesInProof_123 C x₁ = corollariesInProof_123 C x₂ ∧ corollariesInProof_148 C x₁ y₁ =
        (C • W).toAffine.negY (corollariesInProof_123 C x₂) (corollariesInProof_148 C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := mulLeftCancelPowNeZeroEq C hx
      rw [toAffineIdentity_9] at hy
      exact hxy ⟨rfl, mulLeftCancelPowNeZeroEq_2 C hy⟩
    show toAffinePoint_31 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, toAffineIdentity_5 W C h₁.1 h₂.1 hxy, toAffineIdentity_7,
      toAffineIdentity_10]
    exact ⟨rfl, rfl⟩

private def toAffinePoint_35 [DecidableEq F] :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := toAffinePoint_31 W C
  map_zero' := rfl
  map_add' := addIdentity_351 W C

private lemma injectiveInProof_95 :
    Function.Injective (toAffinePoint_31 W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
    rw [Affine.Point.some.injEq] at h'
    obtain rfl := mulLeftCancelPowNeZeroEq C h'.1
    obtain rfl := mulLeftCancelPowNeZeroEq_2 C h'.2
    rfl

private lemma surjectiveInProof_16 :
    Function.Surjective (toAffinePoint_31 W C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨.zero, rfl⟩
  have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
  have hX : corollariesInProof_123 C ((C.u : F) ^ 2 * x' + C.r) = x' := by
    simp only [corollariesInProof_123]
    linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
  have hY : corollariesInProof_148 C ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
    simp only [corollariesInProof_148]
    linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
      ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
  refine ⟨.some _ _ ((toAffineIff W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩

theorem addEquivOfBijective_2 : WeierstrassCurveVariableChange_2 := by
  intro W C
  refine ⟨AddEquiv.ofBijective (toAffinePoint_35 W C)
    ⟨injectiveInProof_95 W C, surjectiveInProof_16 W C⟩,
    ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2, -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r),
    pow_ne_zero _ (Units.ne_zero _), fun x y h ↦ ?_⟩
  have hx : corollariesInProof_123 C x =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * x + -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r) := by
    simp only [corollariesInProof_123]
    ring
  refine ⟨corollariesInProof_148 C x y, hx ▸ (toAffineIff W C x y).mpr h, ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hx, rfl⟩

end Corollaries
