module
public import P.SmallPlaneModels.ChartEquations.ArithmeticPolynomial

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S]

private theorem addIdentity_892 (u v : R[X][Y]) : arithmeticGt_5 (u + v) = arithmeticGt_5 u + arithmeticGt_5 v := by
  simp only [arithmeticGt_5, map_add]

private theorem monomialIdentity_45 (n : ℕ) (a : R[X]) : arithmeticGt_5 (monomial n a) = monomial n (derivative a) := by
  rw [arithmeticGt_5, Bivariate.swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, Bivariate.swap_map_C, Bivariate.swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

theorem coeffEqDerivative_6 (u : R[X][Y]) (j : ℕ) : (arithmeticGt_5 u).coeff j = derivative (u.coeff j) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [addIdentity_892, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n a =>
    rw [monomialIdentity_45, coeff_monomial, coeff_monomial]
    by_cases h : n = j <;> simp [h]

theorem addIdentity_534 (u v : R[X][Y]) : arithmeticGt_5 (u + v) = arithmeticGt_5 u + arithmeticGt_5 v :=
  addIdentity_892 u v

theorem arithmeticGtIdentity (u v : R[X][Y]) : arithmeticGt_5 (u - v) = arithmeticGt_5 u - arithmeticGt_5 v := by
  ext1 j; simp [coeffEqDerivative_6]

theorem mulEqAdd_67 (u v : R[X][Y]) : arithmeticGt_5 (u * v) = arithmeticGt_5 u * v + u * arithmeticGt_5 v := by
  simp only [arithmeticGt_5, map_mul, derivative_mul, map_add, Bivariate.swap_swap_apply]

theorem derivativeIdentity_19 (q : R[X]) : arithmeticGt_5 (C q : R[X][Y]) = C (derivative q) := by
  ext1 j; rw [coeffEqDerivative_6, coeff_C, coeff_C]; split_ifs <;> simp

theorem valueEqZero_1257 : arithmeticGt_5 (Y : R[X][Y]) = 0 := by
  ext1 j; rw [coeffEqDerivative_6, coeff_X, coeff_zero]; split_ifs <;> simp

theorem mapRingHomIdentity_16 (f : R →+* S) (u : R[X][Y]) :
    arithmeticGt_5 (u.map (mapRingHom f)) = (arithmeticGt_5 u).map (mapRingHom f) := by
  ext1 j
  rw [coeff_map, coeffEqDerivative_6, coeffEqDerivative_6, coeff_map]
  exact derivative_map _ _

theorem addIdentity_637 (G u v : R[X][Y]) : arithmeticGt_4 G (u + v) = arithmeticGt_4 G u + arithmeticGt_4 G v := by
  simp only [arithmeticGt_4, addIdentity_534, derivative_add]; ring

theorem subIdentity_223 (G u v : R[X][Y]) : arithmeticGt_4 G (u - v) = arithmeticGt_4 G u - arithmeticGt_4 G v := by
  simp only [arithmeticGt_4, arithmeticGtIdentity, derivative_sub]; ring

theorem mulEqAdd_123 (G u v : R[X][Y]) : arithmeticGt_4 G (u * v) = arithmeticGt_4 G u * v + u * arithmeticGt_4 G v := by
  simp only [arithmeticGt_4, mulEqAdd_67, derivative_mul]; ring

theorem arithmeticGtEqZero (G : R[X][Y]) : arithmeticGt_4 G G = 0 := by
  simp only [arithmeticGt_4]; ring

theorem derivativeIdentity_32 (G : R[X][Y]) (q : R[X]) : arithmeticGt_4 G (C q) = derivative G * C (derivative q) := by
  simp [arithmeticGt_4, derivativeIdentity_19]

theorem mapRingHomIdentity_25 (f : R →+* S) (G u : R[X][Y]) :
    arithmeticGt_4 (G.map (mapRingHom f)) (u.map (mapRingHom f)) = (arithmeticGt_4 G u).map (mapRingHom f) := by
  simp only [arithmeticGt_4, Polynomial.map_sub, Polynomial.map_mul, derivative_map, mapRingHomIdentity_16]

theorem mapRingHomIdentity_2 (f : R →+* S) (G d a : R[X][Y]) :
    arithmeticGt (G.map (mapRingHom f)) (d.map (mapRingHom f)) (a.map (mapRingHom f)) =
      (arithmeticGt G d a).map (mapRingHom f) := by
  simp only [arithmeticGt, mapRingHomIdentity_25, Polynomial.map_sub, Polynomial.map_mul]

private theorem arithmeticGtIdentity_2 (c : R) (u : R[X][Y]) : arithmeticGt_5 (c • u) = c • arithmeticGt_5 u := by
  ext1 j; simp [coeffEqDerivative_6]

private theorem derivativeSmulSmulSubEq (G : R[X][Y]) (c : R) (u : R[X][Y]) :
    arithmeticGt_4 G (c • u) = c • arithmeticGt_4 G u := by
  simp only [arithmeticGt_4, arithmeticGtIdentity_2, derivative_smul, smul_sub, mul_smul_comm]

private theorem sumIdentity_631 {α : Type} (s : Finset α) (G : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    arithmeticGt_4 G (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • arithmeticGt_4 G (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [arithmeticGt_4, arithmeticGt_5, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_637, derivativeSmulSmulSubEq, ih]

theorem sumIdentity_227 {α : Type} (s : Finset α) (G d : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    arithmeticGt G d (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • arithmeticGt G d (v a) := by
  rw [arithmeticGt, sumIdentity_631, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [arithmeticGt, smul_sub, mul_smul_comm, smul_mul_assoc]

private def MvPolynomialReflMoveIntegerCases [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) : Prop :=
  d (aevalAeval x y u) = aevalAeval x y (arithmeticGt_5 u) * d x + aevalAeval x y (derivative u) * d y

theorem aevalAevalIdentity_10 [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) :
    d (aevalAeval x y u) = aevalAeval x y (arithmeticGt_5 u) * d x + aevalAeval x y (derivative u) * d y := by
  have hmul : ∀ p q : R[X][Y], MvPolynomialReflMoveIntegerCases d x y p → MvPolynomialReflMoveIntegerCases d x y q → MvPolynomialReflMoveIntegerCases d x y (p * q) := by
    intro p q hp hq
    simp only [MvPolynomialReflMoveIntegerCases] at hp hq ⊢
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, mulEqAdd_67, derivative_mul]
    simp only [map_add, map_mul]
    ring
  have haddImpl : ∀ p q : R[X][Y], MvPolynomialReflMoveIntegerCases d x y p → MvPolynomialReflMoveIntegerCases d x y q → MvPolynomialReflMoveIntegerCases d x y (p + q) := by
    intro p q hp hq
    simp only [MvPolynomialReflMoveIntegerCases] at hp hq ⊢
    rw [map_add, map_add, hp, hq, addIdentity_534, derivative_add]
    simp only [map_add]
    ring
  have hIntegrableGtMul : ∀ r : R, MvPolynomialReflMoveIntegerCases d x y (C (C r)) := by
    intro r
    simp [MvPolynomialReflMoveIntegerCases, derivativeIdentity_19]
  have hX : MvPolynomialReflMoveIntegerCases d x y (C X) := by
    simp [MvPolynomialReflMoveIntegerCases, derivativeIdentity_19]
  have hY : MvPolynomialReflMoveIntegerCases d x y Y := by
    simp [MvPolynomialReflMoveIntegerCases, valueEqZero_1257]
  have hC : ∀ a : R[X], MvPolynomialReflMoveIntegerCases d x y (C a) := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact hIntegrableGtMul r
    | add p q hp hq => rw [C_add]; exact haddImpl _ _ hp hq
    | monomial n r h => rw [pow_succ, ← mul_assoc, C_mul]; exact hmul _ _ h hX
  have : MvPolynomialReflMoveIntegerCases d x y u := by
    induction u using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact haddImpl _ _ hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact hmul _ _ h hY
  exact this

theorem aevalAevalIdentity_3 [Algebra R S] (d : Derivation R S S) {x y : S} {G : R[X][Y]}
    (hG : aevalAeval x y G = 0) (u : R[X][Y]) :
    aevalAeval x y (arithmeticGt_4 G u) * d x = aevalAeval x y (derivative G) * d (aevalAeval x y u) := by
  have hu := aevalAevalIdentity_10 d x y u
  have h := aevalAevalIdentity_10 d x y G
  rw [hG, map_zero] at h
  simp only [arithmeticGt_4, map_sub, map_mul]
  linear_combination (-aevalAeval x y (derivative G)) * hu + aevalAeval x y (derivative u) * h

end Arithmetic.CurveReduction
