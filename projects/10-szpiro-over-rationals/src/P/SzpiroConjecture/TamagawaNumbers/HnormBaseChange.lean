module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem normLtOne_15 {a : ℤ_[p]} (h : (p : ℤ_[p]) ^ 1 ∣ a) :
    ‖(a : ℚ_[p])‖ < 1 := by
  rw [PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_lt_one_iff_dvd]
  simpa using h

private theorem normLtC_4 {a b : ℚ_[p]} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) :
    ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private theorem oneLeBaseChange {W : WeierstrassCurve ℤ_[p]}
    (hW : HasCoefficientOrders W 1 1 1 1 1) {x₁ x₂ ℓ : ℚ_[p]} (hx₁ : ‖x₁‖ < 1) (hx₂ : ‖x₂‖ < 1)
    (hℓ : 1 ≤ ‖ℓ‖) : 1 ≤ ‖(W.baseChange ℚ_[p]).toAffine.addX x₁ x₂ ℓ‖ := by
  obtain ⟨h₁, h₂, -, -, -⟩ := hW
  have ha₁ := normLtOne_15 h₁
  have ha₂ := normLtOne_15 h₂
  have hsq : 1 ≤ ‖ℓ ^ 2‖ := by rw [norm_pow]; nlinarith
  have hrestImpl : ‖(W.a₁ : ℚ_[p]) * ℓ + -(W.a₂ : ℚ_[p]) + -x₁ + -x₂‖ < ‖ℓ ^ 2‖ := by
    refine normLtC_4 (normLtC_4 (normLtC_4 ?_ ?_) ?_) ?_
    · rw [norm_mul, norm_pow]
      nlinarith [norm_nonneg (W.a₁ : ℚ_[p])]
    all_goals rw [norm_neg]; linarith
  have hx : (W.baseChange ℚ_[p]).toAffine.addX x₁ x₂ ℓ =
      ℓ ^ 2 + ((W.a₁ : ℚ_[p]) * ℓ + -(W.a₂ : ℚ_[p]) + -x₁ + -x₂) := by
    simp only [Affine.addX, baseChange, map_a₁, map_a₂, PadicInt.algebraMap_apply]
    ring
  rw [hx, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrestImpl.ne']
  exact hsq.trans (le_max_left _ _)

private theorem oneLeNorm_26 {a b : ℚ_[p]} {r : ℝ} (hb : b ≠ 0) (hbrImpl : ‖b‖ ≤ r)
    (hra : r ≤ ‖a‖) : 1 ≤ ‖a / b‖ := by
  rw [norm_div, one_le_div (norm_pos_iff.2 hb)]
  linarith

open scoped Classical in
private theorem oneLeBaseChange_2 {W : WeierstrassCurve ℤ_[p]} {x₁ y₁ x₂ y₂ : ℚ_[p]} {r : ℝ}
    (h₁ : (W.baseChange ℚ_[p]).toAffine.Equation x₁ y₁)
    (h₂ : (W.baseChange ℚ_[p]).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂)) (hr : 0 < r)
    (h : ‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) :
    1 ≤ ‖(W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂‖ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (W.baseChange ℚ_[p]).toAffine.negY x₁ y₂ := fun hy => hxy ⟨rfl, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    rw [Affine.slope_of_Y_ne rfl hy]
    rcases h with ⟨-, h⟩ | ⟨hD, hN⟩
    · simp only [sub_self, norm_zero] at h
      linarith
    refine oneLeNorm_26 (sub_ne_zero.2 hy) (le_of_eq_of_le ?_ hD) (hN.trans_eq ?_)
    all_goals
      simp only [Affine.negY, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
        PadicInt.algebraMap_apply]
      ring_nf
  rw [Affine.slope_of_X_ne hx]
  rcases h with ⟨hX, hY⟩ | ⟨hD, hN⟩
  · exact oneLeNorm_26 (sub_ne_zero.2 hx) hX hY
  have hidImpl : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂) := by
    rw [Affine.equation_iff] at h₁ h₂
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      PadicInt.algebraMap_apply] at h₁ h₂
    linear_combination h₁ - h₂
  have hD0 : y₁ + y₂ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
    intro hD0
    rw [hD0, mul_zero, eq_comm, mul_eq_zero] at hidImpl
    have inlInr := hidImpl.resolve_left (sub_ne_zero.2 hx)
    rw [inlInr, norm_zero] at hN
    linarith
  have equationInProof : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ -
      W.a₁ * y₂) / (y₁ + y₂ + W.a₁ * x₁ + W.a₃) := by
    rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
    linear_combination hidImpl
  rw [equationInProof]
  exact oneLeNorm_26 hD0 hD hN

open scoped Classical in
theorem hnormBaseChange : CorollariesCondition_468 := by
  intro hnorm p _ W x₁ y₁ x₂ y₂ h₁ h₂ r hW hx₁ hx₂ hr h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact zeroMemNonsingularPoints W
  rw [Affine.Point.add_some hxy, affineIff]
  intro hsingImpl
  have hsum := (hnorm p W _ _ hW (Affine.nonsingular_add h₁ h₂ hxy).1 hsingImpl).1
  exact (oneLeBaseChange hW hx₁ hx₂ (oneLeBaseChange_2 h₁.1 h₂.1 hxy hr h)).not_gt hsum

end Corollaries
