import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2

noncomputable section

namespace Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory

open MvPolynomial

variable {σ τ F : Type} [Field F]

section Dir

variable [Fintype σ]

theorem addIdentity_360 (x u : σ → F) (p q : MvPolynomial σ ℤ) : differentiableOnGtFderiv x u (p + q) = differentiableOnGtFderiv x u p + differentiableOnGtFderiv x u q := by
  simp only [differentiableOnGtFderiv, map_add, mul_add, Finset.sum_add_distrib]

theorem subIdentity_185 (x u : σ → F) (p q : MvPolynomial σ ℤ) : differentiableOnGtFderiv x u (p - q) = differentiableOnGtFderiv x u p - differentiableOnGtFderiv x u q := by
  simp only [differentiableOnGtFderiv, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem mulEqAeval_3 (x u : σ → F) (p q : MvPolynomial σ ℤ) :
    differentiableOnGtFderiv x u (p * q) = differentiableOnGtFderiv x u p * aeval x q + aeval x p * differentiableOnGtFderiv x u q := by
  unfold differentiableOnGtFderiv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem mvPolynomialEqZero_24 (x u : σ → F) (c : ℤ) : differentiableOnGtFderiv x u (C c) = 0 := by
  simp only [differentiableOnGtFderiv, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]

theorem mvPolynomialIdentity_109 (x u : σ → F) (l : σ) : differentiableOnGtFderiv x u (X l) = u l := by
  unfold differentiableOnGtFderiv
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [pderiv_X_of_ne (Ne.symm hb), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ l) h), pderiv_X_self, map_one, mul_one]

theorem powIdentity_363 (x u : σ → F) (b : σ) (e : ℕ) : differentiableOnGtFderiv x u (X b ^ e) * x b = e * u b * x b ^ e := by
  induction e with
  | zero => rw [pow_zero, ← C_1, mvPolynomialEqZero_24]; simp
  | succ e ih =>
    rw [pow_succ, mulEqAeval_3, map_pow, aeval_X, mvPolynomialIdentity_109]
    push_cast
    linear_combination x b * ih

theorem bindEqAeval_3 [Fintype τ] (φ : σ → MvPolynomial τ ℤ) (x u : τ → F) (P : MvPolynomial σ ℤ) :
    differentiableOnGtFderiv x u (bind₁ φ P) = differentiableOnGtFderiv (fun a => aeval x (φ a)) (fun a => differentiableOnGtFderiv x u (φ a)) P := by
  induction P using MvPolynomial.induction_on
  next c => rw [bind₁_C_right, mvPolynomialEqZero_24, mvPolynomialEqZero_24]
  next p q hp hq => rw [map_add, addIdentity_360, addIdentity_360, hp, hq]
  next p n hp => rw [map_mul, mulEqAeval_3, mulEqAeval_3, hp, bind₁_X_right, mvPolynomialIdentity_109, aeval_bind₁, aeval_X]

theorem mvPolynomialIdentity_14 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z : σ → F) :
    aeval (c • z) r = c ^ m * aeval z r := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hr.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem powIdentity_305 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z u : σ → F) :
    differentiableOnGtFderiv (c • z) (c • u) r = c ^ m * differentiableOnGtFderiv z u r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, ha⟩ : ∃ a, r = C a :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hr.totalDegree_le)⟩
    rw [ha, mvPolynomialEqZero_24, mvPolynomialEqZero_24, mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold differentiableOnGtFderiv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hr.pderiv (i := l)
    rw [Nat.add_sub_cancel] at h
    rw [mvPolynomialIdentity_14 h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Dir

end Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory
