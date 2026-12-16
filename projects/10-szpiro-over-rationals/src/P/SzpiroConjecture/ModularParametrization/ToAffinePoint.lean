module

public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

@[expose] public section

namespace Corollaries.AddPolynomialLinePolynomialTheory

open WeierstrassCurve Polynomial

open scoped Classical

section SpaceNNRealCondition_2

variable {L : Type*} [Field L]

structure WeierstrassCurveEqnDetLawAddXData (E : WeierstrassCurve L) (x₀ y₀ : L) : Prop where
  eqn : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆
  dX : E.a₁ * y₀ = 3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄
  detLaw : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0

variable {E : WeierstrassCurve L} {x₀ y₀ : L}

lemma toAffineIffPow (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (x y : L) :
    E.toAffine.Equation x y ↔ (y - y₀) ^ 2 + E.a₁ * (x - x₀) * (y - y₀) -
      (E.a₂ + 3 * x₀) * (x - x₀) ^ 2 = (x - x₀) ^ 3 := by
  rw [Affine.equation_iff]
  constructor <;> intro hxy
  · linear_combination hxy - h.eqn - (x - x₀) * h.dX - (y - y₀) * h.detLaw
  · linear_combination hxy + h.eqn + (x - x₀) * h.dX + (y - y₀) * h.detLaw

lemma notAffineNonsingularIff (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : ¬(x = x₀ ∧ y = y₀) := by
  rintro ⟨rfl, rfl⟩
  rcases ((Affine.nonsingular_iff' _ _).1 hn).2 with h1 | h1
  · exact h1 (by linear_combination h.dX)
  · exact h1 h.detLaw

lemma subNeZero_18 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : x - x₀ ≠ 0 := by
  intro hu
  have hs := (toAffineIffPow h x y).1 hn.1
  have hvImpl : (y - y₀) ^ 2 = 0 := by rw [hu] at hs; linear_combination hs
  exact notAffineNonsingularIff h hn
    ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hvImpl)⟩

def addSubgroupInProof_31 (x₀ y₀ γ x y : L) : L := (y - y₀) - γ * (x - x₀)

lemma toAffineIdentity_25 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (x y : L) : addSubgroupInProof_31 x₀ y₀ α x (E.toAffine.negY x y) = -addSubgroupInProof_31 x₀ y₀ β x y := by
  simp only [addSubgroupInProof_31, Affine.negY]
  linear_combination -h.detLaw - (x - x₀) * hsum

lemma mulEqPow_55 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (hprodImpl : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hxy : E.toAffine.Equation x y) :
    addSubgroupInProof_31 x₀ y₀ α x y * addSubgroupInProof_31 x₀ y₀ β x y = (x - x₀) ^ 3 := by
  have hs := (toAffineIffPow h x y).1 hxy
  simp only [addSubgroupInProof_31]
  linear_combination hs - (x - x₀) * (y - y₀) * hsum + (x - x₀) ^ 2 * hprodImpl

lemma hprodPowNeZeroNe (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (hprodImpl : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hn : E.toAffine.Nonsingular x y) :
    addSubgroupInProof_31 x₀ y₀ α x y ≠ 0 ∧ addSubgroupInProof_31 x₀ y₀ β x y ≠ 0 := by
  have hm := mulEqPow_55 h hsum hprodImpl hn.1
  have hu := subNeZero_18 h hn
  have h3 : (x - x₀) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rw [← hm] at h3
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

lemma subEqToAffine (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂) :
    y₂ - y₀ = ℓ * (x₂ - x₀) + (y₁ - y₀ - ℓ * (x₁ - x₀)) ∧
    (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) +
        (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) =
      -(y₁ - y₀ - ℓ * (x₁ - x₀)) * (2 * ℓ + E.a₁) ∧
    (x₁ - x₀) * (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) = (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 := by
  have H := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [← hℓ] at H
  have H0 := congrArg (Polynomial.eval x₀) H
  have H1 := congrArg (Polynomial.eval (x₀ + 1)) H
  simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, eval_neg, eval_mul,
    eval_sub, eval_add, eval_pow, eval_C, eval_X, Affine.addX] at H0 H1
  simp only [Affine.addX]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
      have := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
      subst hx this
      ring
    · rw [hℓ, Affine.slope_of_X_ne hx]
      have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  · linear_combination H1 - H0 - h.dX - ℓ * h.detLaw
  · linear_combination -H0 + h.eqn + (y₁ - y₀ - ℓ * (x₁ - x₀)) * h.detLaw

lemma toAffineEqPow_5 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ γ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hγ : γ ^ 2 + E.a₁ * γ - (E.a₂ + 3 * x₀) = 0) :
    addSubgroupInProof_31 x₀ y₀ γ x₁ y₁ * addSubgroupInProof_31 x₀ y₀ γ x₂ y₂ *
        addSubgroupInProof_31 x₀ y₀ γ (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) =
      (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 3 := by
  obtain ⟨hl2Impl, he2Impl, hExpIdentity_2⟩ := subEqToAffine h h₁ h₂ hxy hℓ
  simp only [addSubgroupInProof_31, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((y₁ - y₀ - γ * (x₁ - x₀)) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      γ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀))) * hl2Impl +
    (ℓ - γ) ^ 3 * hExpIdentity_2 + (ℓ - γ) ^ 2 * (y₁ - y₀ - ℓ * (x₁ - x₀)) * he2Impl +
    (ℓ - γ) * (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * hγ

lemma toAffineEqZero_3 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ α : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hsum : α + α = -E.a₁) (hprodImpl : α * α = -(E.a₂ + 3 * x₀)) :
    (x₁ - x₀) * addSubgroupInProof_31 x₀ y₀ α x₂ y₂ *
        addSubgroupInProof_31 x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (x₂ - x₀) * addSubgroupInProof_31 x₀ y₀ α x₁ y₁ *
        addSubgroupInProof_31 x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (E.toAffine.addX x₁ x₂ ℓ - x₀) * addSubgroupInProof_31 x₀ y₀ α x₁ y₁ * addSubgroupInProof_31 x₀ y₀ α x₂ y₂ =
    0 := by
  obtain ⟨hl2Impl, he2Impl, hExpIdentity_2⟩ := subEqToAffine h h₁ h₂ hxy hℓ
  simp only [addSubgroupInProof_31, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((x₁ - x₀) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      α * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀)) +
      (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀) * (y₁ - y₀ - α * (x₁ - x₀))) * hl2Impl +
    3 * (ℓ - α) ^ 2 * hExpIdentity_2 + 2 * (ℓ - α) * (y₁ - y₀ - ℓ * (x₁ - x₀)) * he2Impl +
    (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * ((2 * α - ℓ) * hsum - hprodImpl)

end SpaceNNRealCondition_2

section leftMulMatrixInProof_3

variable {L : Type*} [Field L] {E : WeierstrassCurve L} {x₀ y₀ α β : L}

noncomputable def toAffinePoint_18 (x₀ y₀ α β : L) : E.toAffine.Point → L
  | .zero => 1
  | .some x y _ => addSubgroupInProof_31 x₀ y₀ α x y / addSubgroupInProof_31 x₀ y₀ β x y

noncomputable def toAffinePoint_25 (x₀ y₀ α : L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => (x - x₀) / addSubgroupInProof_31 x₀ y₀ α x y

lemma valueNeZero_141 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hsum : α + β = -E.a₁)
    (hprodImpl : α * β = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) : toAffinePoint_18 x₀ y₀ α β P ≠ 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact one_ne_zero
  · exact div_ne_zero (hprodPowNeZeroNe h hsum hprodImpl hn).1
      (hprodPowNeZeroNe h hsum hprodImpl hn).2

lemma addEqMul_43 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hsum : α + β = -E.a₁)
    (hprodImpl : α * β = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    toAffinePoint_18 x₀ y₀ α β (P + Q) = toAffinePoint_18 x₀ y₀ α β P * toAffinePoint_18 x₀ y₀ α β Q := by
  have hα : α ^ 2 + E.a₁ * α - (E.a₂ + 3 * x₀) = 0 := by linear_combination α * hsum - hprodImpl
  have hβ : β ^ 2 + E.a₁ * β - (E.a₂ + 3 * x₀) = 0 := by linear_combination β * hsum - hprodImpl
  have hsum' : β + α = -E.a₁ := by linear_combination hsum
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · obtain ⟨hα₂, hOneBound_49⟩ := hprodPowNeZeroNe h hsum hprodImpl h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (1 : L) = _
      simp only [toAffinePoint_18]
      rw [toAffineIdentity_25 h hsum, toAffineIdentity_25 h hsum']
      field_simp
    · rw [Affine.Point.add_some hxy]
      simp only [toAffinePoint_18]
      obtain ⟨hα₁, hβ₁⟩ := hprodPowNeZeroNe h hsum hprodImpl h₁
      obtain ⟨hα₃, hHprodAffine⟩ := hprodPowNeZeroNe h hsum hprodImpl (Affine.nonsingular_add h₁ h₂ hxy)
      have hA := toAffineEqPow_5 h h₁.1 h₂.1 hxy rfl hα
      have hB := toAffineEqPow_5 h h₁.1 h₂.1 hxy rfl hβ
      simp only [Affine.addY] at hα₃ hHprodAffine ⊢
      rw [toAffineIdentity_25 h hsum] at hα₃ ⊢
      rw [toAffineIdentity_25 h hsum'] at hHprodAffine ⊢
      rw [div_mul_div_comm, div_eq_div_iff hHprodAffine (mul_ne_zero hβ₁ hOneBound_49)]
      linear_combination hA - hB

lemma addIdentity_1204 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hsum : α + α = -E.a₁)
    (hprodImpl : α * α = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    toAffinePoint_25 x₀ y₀ α (P + Q) = toAffinePoint_25 x₀ y₀ α P + toAffinePoint_25 x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · obtain ⟨hα₂, -⟩ := hprodPowNeZeroNe h hsum hprodImpl h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (0 : L) = _
      simp only [toAffinePoint_25]
      rw [toAffineIdentity_25 h hsum, div_neg, neg_add_cancel]
    · rw [Affine.Point.add_some hxy]
      simp only [toAffinePoint_25]
      obtain ⟨hα₁, -⟩ := hprodPowNeZeroNe h hsum hprodImpl h₁
      obtain ⟨hα₃, -⟩ := hprodPowNeZeroNe h hsum hprodImpl (Affine.nonsingular_add h₁ h₂ hxy)
      have hS := toAffineEqZero_3 h h₁.1 h₂.1 hxy rfl hsum hprodImpl
      simp only [Affine.addY] at hα₃ ⊢
      rw [toAffineIdentity_25 h hsum] at hα₃ ⊢
      rw [div_add_div _ _ hα₁ hα₂, div_eq_div_iff hα₃ (mul_ne_zero hα₁ hα₂)]
      linear_combination hS

noncomputable def toAffinePoint_39 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hsum : α + β = -E.a₁)
    (hprodImpl : α * β = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ Additive Lˣ where
  toFun P := Additive.ofMul (Units.mk0 (toAffinePoint_18 x₀ y₀ α β P) (valueNeZero_141 h hsum hprodImpl P))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    rfl
  map_add' P Q := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    ext
    exact addEqMul_43 h hsum hprodImpl P Q

noncomputable def toAffinePoint_38 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hsum : α + α = -E.a₁)
    (hprodImpl : α * α = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ L where
  toFun := toAffinePoint_25 x₀ y₀ α
  map_zero' := rfl
  map_add' := addIdentity_1204 h hsum hprodImpl

lemma powIdentity_281 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hsum : α + β = -E.a₁)
    (hprodImpl : α * β = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    toAffinePoint_18 x₀ y₀ α β (z • P) = toAffinePoint_18 x₀ y₀ α β P ^ z := by
  show ((Additive.toMul (toAffinePoint_39 h hsum hprodImpl (z • P)) : Lˣ) : L) =
    ((Additive.toMul (toAffinePoint_39 h hsum hprodImpl P) : Lˣ) : L) ^ z
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]

lemma mulIdentity_843 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hsum : α + α = -E.a₁)
    (hprodImpl : α * α = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    toAffinePoint_25 x₀ y₀ α (z • P) = z * toAffinePoint_25 x₀ y₀ α P := by
  show toAffinePoint_38 h hsum hprodImpl (z • P) = z * toAffinePoint_38 h hsum hprodImpl P
  rw [map_zsmul, zsmul_eq_mul]

lemma pEqZero_9 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hNeInProof : α ≠ β)
    (P : E.toAffine.Point) (hP : toAffinePoint_18 x₀ y₀ α β P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [toAffinePoint_18] at hP
    have hβ : addSubgroupInProof_31 x₀ y₀ β x y ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hP
      exact zero_ne_one hP
    have he := (div_eq_one_iff_eq hβ).1 hP
    simp only [addSubgroupInProof_31] at he
    have hm : (β - α) * (x - x₀) = 0 := by linear_combination he
    rcases mul_eq_zero.1 hm with h1 | h1
    · exact hNeInProof (sub_eq_zero.1 h1).symm
    · exact subNeZero_18 h hn h1

lemma pEqZero_10 (h : WeierstrassCurveEqnDetLawAddXData E x₀ y₀) (hsum : α + α = -E.a₁)
    (hprodImpl : α * α = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) (hP : toAffinePoint_25 x₀ y₀ α P = 0) :
    P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [toAffinePoint_25] at hP
    rcases div_eq_zero_iff.1 hP with h1 | h1
    · exact subNeZero_18 h hn h1
    · exact (hprodPowNeZeroNe h hsum hprodImpl hn).1 h1

lemma invOneInvDivEq (P : E.toAffine.Point) :
    toAffinePoint_18 x₀ y₀ β α P = (toAffinePoint_18 x₀ y₀ α β P)⁻¹ := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact inv_one.symm
  · exact (inv_div _ _).symm

end leftMulMatrixInProof_3

end Corollaries.AddPolynomialLinePolynomialTheory
