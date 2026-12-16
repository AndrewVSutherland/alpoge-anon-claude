import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.PlaneCurves.PderivPowPderivCMulTheory

variable {A : Type*} [CommRing A]

def mvPowerSeries_5 (i : Fin 3) (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ : Fin 3 → A) : MvPolynomial (Fin 3) A :=
  C (eval ξ G) * X i ^ δ + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    C (eval ξ (pderiv j G)) * (X i ^ (δ - 1) * (X j - C (ξ j) * X i))

theorem pderivIdentity_7 (j k : Fin 3) (p : MvPolynomial (Fin 3) A) :
    pderiv j (pderiv k p) = pderiv k (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    have hs : ∀ a b : Fin 3, pderiv a (pderiv b (X l : MvPolynomial (Fin 3) A)) = 0 := by
      intro a b
      rw [pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [pderiv_mul, map_add, hp, hs, mul_zero, add_zero]
    ring

theorem pderivEqEval_2 {i k : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ : Fin 3 → A) (hk : k ≠ i) :
    pderiv k (mvPowerSeries_5 i δ G ξ) = C (eval ξ (pderiv k G)) * X i ^ (δ - 1) := by
  have hX : pderiv k (X i : MvPolynomial (Fin 3) A) = 0 := pderiv_X_of_ne (Ne.symm hk)
  have htermImpl : ∀ j, pderiv k (C (eval ξ (pderiv j G)) * (X i ^ (δ - 1) * (X j - C (ξ j) * X i))) =
      if j = k then C (eval ξ (pderiv k G)) * X i ^ (δ - 1) else 0 := by
    intro j
    simp only [pderiv_mul, pderiv_pow, hX, map_sub, mul_zero, zero_mul, zero_add]
    rw [pderiv_X, Pi.single_apply]
    split_ifs with h1
    · subst h1; simp
    · simp
  simp only [mvPowerSeries_5, map_add, map_sum, htermImpl, pderiv_C_mul, pderiv_pow, hX, mul_zero, zero_add]
  rw [Finset.sum_ite_eq']
  simp [hk]

theorem isHomogeneousInProof_31 (i : Fin 3) {δ : ℕ} (G : MvPolynomial (Fin 3) A) (ξ : Fin 3 → A) (hδ : 1 ≤ δ) :
    (mvPowerSeries_5 i δ G ξ).IsHomogeneous δ := by
  have hlinImpl : ∀ j, (X j - C (ξ j) * X i : MvPolynomial (Fin 3) A).IsHomogeneous 1 := by
    intro j
    refine (isHomogeneous_X A j).sub ?_
    simpa using (isHomogeneous_C (Fin 3) (ξ j)).mul (isHomogeneous_X A i)
  refine IsHomogeneous.add ?_ (IsHomogeneous.sum _ _ _ fun j _ => ?_)
  · simpa using (isHomogeneous_C (Fin 3) (eval ξ G)).mul ((isHomogeneous_X A i).pow δ)
  · have h := (isHomogeneous_C (Fin 3) (eval ξ (pderiv j G))).mul
      (((isHomogeneous_X A i).pow (δ - 1)).mul (hlinImpl j))
    convert h using 1
    omega

theorem evalIdentity_278 (i : Fin 3) (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ y : Fin 3 → A) :
    eval y (mvPowerSeries_5 i δ G ξ) = eval ξ G * y i ^ δ + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      eval ξ (pderiv j G) * (y i ^ (δ - 1) * (y j - ξ j * y i)) := by
  simp [mvPowerSeries_5]

theorem evalIdentity_177 {i k : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ y : Fin 3 → A) (hk : k ≠ i) :
    eval y (pderiv k (mvPowerSeries_5 i δ G ξ)) = eval ξ (pderiv k G) * y i ^ (δ - 1) := by
  simp [pderivEqEval_2 δ G ξ hk]

theorem pderivEqZero_10 {i j k : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) (ξ : Fin 3 → A)
    (hj : j ≠ i) (hk : k ≠ i) : pderiv j (pderiv k (mvPowerSeries_5 i δ G ξ)) = 0 := by
  rw [pderivEqEval_2 δ G ξ hk, pderiv_C_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hj)]
  simp

theorem evalEqZero_50 {i : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) {ξ : Fin 3 → A} (hξ : ξ i = 1) :
    eval ξ (G - mvPowerSeries_5 i δ G ξ) = 0 := by
  simp [evalIdentity_278, hξ]

theorem evalEqZero_45 {i k : Fin 3} (δ : ℕ) (G : MvPolynomial (Fin 3) A) {ξ : Fin 3 → A}
    (hξ : ξ i = 1) (hk : k ≠ i) : eval ξ (pderiv k (G - mvPowerSeries_5 i δ G ξ)) = 0 := by
  simp [evalIdentity_177 δ G ξ ξ hk, hξ]

end Arithmetic.MilnorWood.PlaneCurves.PderivPowPderivCMulTheory
