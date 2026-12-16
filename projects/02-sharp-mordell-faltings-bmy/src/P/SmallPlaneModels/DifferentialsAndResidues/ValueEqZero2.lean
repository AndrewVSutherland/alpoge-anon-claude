module
public import P.SmallPlaneModels.DifferentialsAndResidues.Shift

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open Polynomial TruncatedWittVectorCarrier
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p] {red : A →+* K}

omit [Algebra k K] in
theorem RedMapAddMapMulRedData.aevalAevalEqRed {D : A → K} (hD : RedMapAddMapMulRedData p k red D) {x : A} (hx : D x = 0) (y : A)
    (Q : (TruncatedWittVectorCarrier p k)[X][Y]) : D (aevalAeval x y Q) = red (aevalAeval x y (derivative Q)) ^ p * D y := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hAddEqMapAdd_2 : ∀ u v, D (u + v) = D u + D v := hD.map_add
  have hMulEqRed : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u := hD.map_mul
  have haddImpl : ∀ a b : K, (a + b) ^ p = a ^ p + b ^ p := fun a b => add_pow_char (x := a) (y := b) (p := p)
  have hC : ∀ a : (TruncatedWittVectorCarrier p k)[X], D (aeval x a) = 0 := by
    intro a
    induction a using Polynomial.induction_on with
    | C l => rw [aeval_C]; exact hD.map_algebraMap l
    | add f g hf hg => rw [_root_.map_add, hAddEqMapAdd_2, hf, hg, add_zero]
    | monomial n l ih =>
      rw [pow_succ, ← mul_assoc, _root_.map_mul, aeval_X, hMulEqRed, hx, ih, mul_zero, mul_zero, add_zero]
  have hmul : ∀ Q R : (TruncatedWittVectorCarrier p k)[X][Y],
      D (aevalAeval x y Q) = red (aevalAeval x y (derivative Q)) ^ p * D y →
      D (aevalAeval x y R) = red (aevalAeval x y (derivative R)) ^ p * D y →
      D (aevalAeval x y (Q * R)) = red (aevalAeval x y (derivative (Q * R))) ^ p * D y := by
    intro Q R hQ hR
    rw [_root_.map_mul, hMulEqRed, hQ, hR, derivative_mul, _root_.map_add, _root_.map_mul, _root_.map_mul,
      _root_.map_add, haddImpl, _root_.map_mul, _root_.map_mul,
      mul_pow, mul_pow]
    ring
  induction Q using Polynomial.induction_on with
  | C a =>
    rw [aevalAeval_C, hC, derivative_C, map_zero, map_zero, zero_pow hp, zero_mul]
  | add f g hf hg =>
    rw [_root_.map_add, hAddEqMapAdd_2, hf, hg, derivative_add, _root_.map_add, _root_.map_add, haddImpl, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    refine hmul _ _ ih ?_
    rw [derivative_X, map_one, map_one, one_pow, one_mul, aevalAeval_Y]

omit [Algebra k K] in
theorem RedMapAddMapMulRedData.valueEqZero_492 {D : A → K} (hD : RedMapAddMapMulRedData p k red D) {x y : A} (hx : D x = 0)
    {G : (TruncatedWittVectorCarrier p k)[X][Y]} (hG : aevalAeval x y G = 0) (hG' : red (aevalAeval x y (derivative G)) ≠ 0)
    (hgen : ∀ u : A, ∃ Q Q' : (TruncatedWittVectorCarrier p k)[X][Y], red (aevalAeval x y Q') ≠ 0 ∧
      u * aevalAeval x y Q' = aevalAeval x y Q) (u : A) : D u = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hy : D y = 0 := by
    have h := hD.aevalAevalEqRed hx y G
    rw [hG] at h
    have h0 : D 0 = 0 := by
      have h2 := hD.map_add 0 0
      rw [add_zero] at h2
      exact left_eq_add.mp h2
    rw [h0, eq_comm, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero p hG')
  obtain ⟨Q, Q', hQ', hCastRingHomEqMvPolynomial⟩ := hgen u
  have h := hD.map_mul u (aevalAeval x y Q')
  rw [hCastRingHomEqMvPolynomial, hD.aevalAevalEqRed hx y Q, hD.aevalAevalEqRed hx y Q', hy] at h
  simp only [mul_zero, zero_add] at h
  rw [eq_comm, mul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero p hQ')

end Arithmetic.CurveReduction
