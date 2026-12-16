module

public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition2

@[expose] public section

namespace Corollaries

open WeierstrassCurve

section Change

variable {F : Type} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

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

open Classical in
private lemma addIdentity_351 [DecidableEq F] (P Q : W.toAffine.Point) :
    toAffinePoint_31 W C (P + Q) = toAffinePoint_31 W C P + toAffinePoint_31 W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · change toAffinePoint_31 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (corollariesInProof_123 C) hxy.1) ?_).symm
    rw [toAffineIdentity_9, hxy.2, hxy.1]
  · have hxy' : ¬(corollariesInProof_123 C x₁ = corollariesInProof_123 C x₂ ∧ corollariesInProof_148 C x₁ y₁ =
        (C • W).toAffine.negY (corollariesInProof_123 C x₂) (corollariesInProof_148 C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := mulLeftCancelPowNeZeroEq C hx
      rw [toAffineIdentity_9] at hy
      exact hxy ⟨rfl, mulLeftCancelPowNeZeroEq_2 C hy⟩
    change toAffinePoint_31 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, toAffineIdentity_5 W C h₁.1 h₂.1 hxy, toAffineIdentity_7,
      toAffineIdentity_10]
    exact ⟨rfl, rfl⟩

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
  change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩


variable {W C}

private def toAffinePoint_16 {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point → E.toAffine.Point
  | .zero => .zero
  | .some x y hn => .some (corollariesInProof_123 C x) (corollariesInProof_148 C x y)
      (h ▸ (toAffineIff W C x y).mpr hn)

private lemma corollariesEq_2 (P : W.toAffine.Point) :
    toAffinePoint_16 (rfl : C • W = C • W) P = toAffinePoint_31 W C P := by
  cases P <;> rfl

open Classical in
private lemma addIdentity_492 {E : WeierstrassCurve F} (h : C • W = E)
    (P Q : W.toAffine.Point) : toAffinePoint_16 h (P + Q) = toAffinePoint_16 h P + toAffinePoint_16 h Q := by
  subst h
  simp only [corollariesEq_2]
  exact addIdentity_351 W C P Q

private lemma bijectiveInProof_24 {E : WeierstrassCurve F} (h : C • W = E) :
    Function.Bijective (toAffinePoint_16 h) := by
  subst h
  have he : toAffinePoint_16 (rfl : C • W = C • W) = toAffinePoint_31 W C := funext corollariesEq_2
  rw [he]
  exact ⟨injectiveInProof_95 W C, surjectiveInProof_16 W C⟩

open Classical in
private noncomputable def toAffinePoint_23 {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point ≃+ E.toAffine.Point :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (toAffinePoint_16 h) (addIdentity_492 h)) (bijectiveInProof_24 h)

private lemma xRepIdentity_10 {E : WeierstrassCurve F} (h : C • W = E) (P : W.toAffine.Point)
    (hP : P ≠ 0) : (toAffinePoint_16 h P).xRep 0 = corollariesInProof_123 C (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hn => rfl

private lemma twoCubicIdentity_5 {E : WeierstrassCurve F} (h : C • W = E) (x : F) :
    twoCubic E (corollariesInProof_123 C x) = ((C.u⁻¹ : Fˣ) : F) ^ 6 * twoCubic W x := by
  subst h
  simp only [twoCubic, variableChange_b₂, variableChange_b₄, variableChange_b₆, corollariesInProof_123]
  ring

private lemma powIdentity_437 {E : WeierstrassCurve F} (h : C • W = E) :
    E.Δ = ((C.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ := by
  subst h
  exact variableChange_Δ W C

open Classical in
private lemma unitsNeZeroEq_2 {E : WeierstrassCurve F} (h : C • W = E)
    (p : ℕ) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    icoTwoCubic E p (toAffinePoint_16 h T) = icoTwoCubic W p T := by
  have hvImpl : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hk : ∀ k ∈ Finset.Ico 1 p, twoCubic E ((k • toAffinePoint_16 h T).xRep 0) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * twoCubic W ((k • T).xRep 0) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hNeInProof : k • T ≠ 0 := fun h0 ↦ by
      have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
      omega
    have hmul : k • toAffinePoint_16 h T = toAffinePoint_16 h (k • T) :=
      (map_nsmul (toAffinePoint_23 h) k T).symm
    rw [hmul, xRepIdentity_10 h _ hNeInProof, twoCubicIdentity_5 h]
  unfold icoTwoCubic
  rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    powIdentity_437 h, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h12 : ((C.u⁻¹ : Fˣ) : F) ^ (6 * ((p - 1) * 2)) = ((C.u⁻¹ : Fˣ) : F) ^ (12 * (p - 1)) := by
    ring_nf
  rw [h12, mul_div_mul_left _ _ (pow_ne_zero _ hvImpl)]


private lemma unitsNeZeroEq {E : WeierstrassCurve F} {C' : VariableChange F}
    (h : C • W = E) (h' : C' • W = E) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (hValueNeZero_19 : W.c₆ ≠ 0) :
    (∀ P, toAffinePoint_16 h' P = toAffinePoint_16 h P) ∨ ∀ P, toAffinePoint_16 h' P = -toAffinePoint_16 h P := by
  subst h
  have hvImpl : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have e4 := congrArg WeierstrassCurve.c₄ h'
  have e6 := congrArg WeierstrassCurve.c₆ h'
  have e1 := congrArg WeierstrassCurve.a₁ h'
  have e2 := congrArg WeierstrassCurve.a₂ h'
  have e3Impl := congrArg WeierstrassCurve.a₃ h'
  rw [variableChange_c₄, variableChange_c₄] at e4
  rw [variableChange_c₆, variableChange_c₆] at e6
  rw [variableChange_a₁, variableChange_a₁] at e1
  rw [variableChange_a₂, variableChange_a₂] at e2
  rw [variableChange_a₃, variableChange_a₃] at e3Impl
  have f4 := mul_right_cancel₀ hc₄ e4
  have pairIdentity_2 := mul_right_cancel₀ hValueNeZero_19 e6
  have f2 : ((C.u⁻¹ : Fˣ) : F) ^ 4 *
      (((C'.u⁻¹ : Fˣ) : F) ^ 2 - ((C.u⁻¹ : Fˣ) : F) ^ 2) = 0 := by
    linear_combination pairIdentity_2 - ((C'.u⁻¹ : Fˣ) : F) ^ 2 * f4
  have hsq : (((C'.u⁻¹ : Fˣ) : F) - ((C.u⁻¹ : Fˣ) : F)) *
      (((C'.u⁻¹ : Fˣ) : F) + ((C.u⁻¹ : Fˣ) : F)) = 0 := by
    linear_combination (mul_eq_zero.mp f2).resolve_left (pow_ne_zero 4 hvImpl)
  rcases mul_eq_zero.mp hsq with hm | hp
  · left
    have hvv : ((C'.u⁻¹ : Fˣ) : F) = ((C.u⁻¹ : Fˣ) : F) := sub_eq_zero.mp hm
    rw [hvv] at e1 e2 e3Impl
    have hs : C'.s = C.s := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s - C.s)) = 0 := by linear_combination e1
      simpa [hvImpl, h2, sub_eq_zero] using this
    rw [hs] at e2
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by linear_combination e2
      simpa [hvImpl, h3, sub_eq_zero] using this
    rw [hr] at e3Impl
    have ht : C'.t = C.t := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t - C.t)) = 0 := by linear_combination e3Impl
      simpa [hvImpl, h2, sub_eq_zero] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      rw [Affine.Point.some.injEq]
      simp only [corollariesInProof_123, corollariesInProof_148]
      rw [hvv, hs, hr, ht]
      exact ⟨rfl, rfl⟩
  · right
    have submoduleZMod_125 : ((C'.u⁻¹ : Fˣ) : F) = -((C.u⁻¹ : Fˣ) : F) := eq_neg_of_add_eq_zero_left hp
    rw [submoduleZMod_125] at e1 e2 e3Impl
    have hs : C'.s + C.s + W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s + C.s + W.a₁)) = 0 := by linear_combination -e1
      simpa [hvImpl, h2] using this
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by
        linear_combination e2 + ((C.u⁻¹ : Fˣ) : F) ^ 2 * (C'.s - C.s) * hs
      simpa [hvImpl, h3, sub_eq_zero] using this
    rw [hr] at e3Impl
    have ht : C'.t + C.t + W.a₃ + C.r * W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t + C.t + W.a₃ + C.r * W.a₁)) = 0 := by
        linear_combination -e3Impl
      simpa [hvImpl, h2] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = -Affine.Point.some _ _ _
      rw [Affine.Point.neg_some, Affine.Point.some.injEq, toAffineIdentity_9]
      simp only [corollariesInProof_123, corollariesInProof_148, Affine.negY]
      rw [submoduleZMod_125, hr]
      constructor
      · ring
      · linear_combination ((C.u⁻¹ : Fˣ) : F) ^ 3 * (x - C.r) * hs +
          ((C.u⁻¹ : Fˣ) : F) ^ 3 * ht

end Change

private lemma weierstrassCurveEqPow_9 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (weierstrassCurve_7 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp only [weierstrassCurve_7, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp
  ring

private lemma weierstrassCurveEqSub_5 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (weierstrassCurve_7 j).c₄ = j / (j - 1728) := by
  simp only [weierstrassCurve_7, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

section Galois

variable {F : Type} [Field F]

private lemma baseChangeEqAlgebraMap_7 (V : WeierstrassCurve F) :
    V.baseChange (AlgebraicClosure F) = V.map (algebraMap F (AlgebraicClosure F)) := rfl

private lemma algebraicClosureEqBaseChange {W N : WeierstrassCurve F} {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    C.map ((σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →+* AlgebraicClosure F) • W.baseChange (AlgebraicClosure F) =
        N.baseChange (AlgebraicClosure F) := by
  rw [← map_baseChange W (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F), map_variableChange,
    h, map_baseChange]

private lemma affinePointEq_2 {W N : WeierstrassCurve F}
    {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W) :
    pointsAlgebraicClosure N σ (toAffinePoint_16 h P) = toAffinePoint_16 (algebraicClosureEqBaseChange h σ) (pointsAlgebraicClosure W σ P) := by
  cases P with
  | zero => rfl
  | some x y hn =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp [corollariesInProof_123, corollariesInProof_148, VariableChange.map]

end Galois

theorem jInvSubNeZero : NumberFieldWeierstrassCurveCondition_83 := by
  classical
  intro F _ _ W hΔ hj0 hj1
  have hd : jInv W - 1728 ≠ 0 := sub_ne_zero.mpr hj1
  have hArithmeticIdentity_2 : (weierstrassCurve_7 (jInv W)).Δ ≠ 0 := by
    rw [weierstrassCurveEqPow_9 _ hd]
    exact div_ne_zero (pow_ne_zero 2 hj0) (pow_ne_zero 3 hd)
  have algebraicNumbersInr : jInv (weierstrassCurve_7 (jInv W)) = jInv W := by
    change (weierstrassCurve_7 (jInv W)).c₄ ^ 3 / (weierstrassCurve_7 (jInv W)).Δ = jInv W
    rw [weierstrassCurveEqSub_5 _ hd, weierstrassCurveEqPow_9 _ hd]
    field_simp
  refine ⟨hArithmeticIdentity_2, algebraicNumbersInr, ?_⟩
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hc4Impl : W.c₄ ≠ 0 := fun h ↦ hj0 (by simp [jInv, h])
  have hc6Impl : W.c₆ ≠ 0 := fun h ↦ hj1 (by
    have hr := W.c_relation
    rw [h] at hr
    unfold jInv
    field_simp
    linear_combination -hr)
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [baseChangeEqAlgebraMap_7, map_Δ]; exact ((map_ne_zero _).mpr hΔ).isUnit⟩
  have : ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [baseChangeEqAlgebraMap_7, map_Δ]; exact ((map_ne_zero _).mpr hArithmeticIdentity_2).isUnit⟩
  have hJLeK : (W.baseChange (AlgebraicClosure F)).j =
      ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)).j := by
    have key : ∀ V : WeierstrassCurve F, ∀ _ : (V.baseChange (AlgebraicClosure F)).IsElliptic,
        (V.baseChange (AlgebraicClosure F)).j = algebraMap F (AlgebraicClosure F) (jInv V) := by
      intro V _
      simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
      rw [baseChangeEqAlgebraMap_7, map_Δ, map_c₄, jInv, div_eq_inv_mul, map_mul, map_inv₀, map_pow]
    rw [key W inferInstance, key _ inferInstance, algebraicNumbersInr]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ hJLeK
  have hBaseChangeDistinct_4 : (W.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := by
    rw [baseChangeEqAlgebraMap_7, map_c₄]; exact (map_ne_zero _).mpr hc4Impl
  have hBaseChangeDistinct_6 : (W.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := by
    rw [baseChangeEqAlgebraMap_7, map_c₆]; exact (map_ne_zero _).mpr hc6Impl
  refine ⟨toAffinePoint_23 hC, fun σ ↦ ?_, fun p T hT ↦ (unitsNeZeroEq_2 hC p T hT).symm⟩
  rcases unitsNeZeroEq hC (algebraicClosureEqBaseChange hC σ) two_ne_zero three_ne_zero hBaseChangeDistinct_4 hBaseChangeDistinct_6
    with hs | hs
  · refine ⟨1, Or.inl rfl, fun P ↦ ?_⟩
    rw [one_smul]
    change toAffinePoint_16 hC (pointsAlgebraicClosure W σ P) = pointsAlgebraicClosure _ σ (toAffinePoint_16 hC P)
    rw [affinePointEq_2 hC σ, hs]
  · refine ⟨-1, Or.inr rfl, fun P ↦ ?_⟩
    rw [neg_one_zsmul]
    change toAffinePoint_16 hC (pointsAlgebraicClosure W σ P) = -pointsAlgebraicClosure _ σ (toAffinePoint_16 hC P)
    rw [affinePointEq_2 hC σ, hs, neg_neg]

end Corollaries
