import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

private theorem coeffEqMvPolynomial_2 (i : Fin 2) (G : (subringInProof_4 F)[X]) (n : ℕ) :
    (natDegreeBound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [natDegreeBound, Polynomial.coeff_monomial, h]

private theorem matrixNegRight (i : Fin 2) (G H : (subringInProof_4 F)[X]) : natDegreeBound i (G + H) = natDegreeBound i G + natDegreeBound i H := by
  ext1 n
  simp [coeffEqMvPolynomial_2]

private theorem mulEqEval (i : Fin 2) (G H : (subringInProof_4 F)[X]) : natDegreeBound i (G * H) = natDegreeBound i G * H + G * natDegreeBound i H := by
  ext1 n
  simp only [coeffEqMvPolynomial_2, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem polynomialIdentity_13 (i : Fin 2) (a : subringInProof_4 F) : natDegreeBound i (Polynomial.C a) =
    Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [coeffEqMvPolynomial_2, Polynomial.coeff_C, hn]

private theorem polynomialEqZero (i : Fin 2) : natDegreeBound i (Polynomial.X : (subringInProof_4 F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [coeffEqMvPolynomial_2, Polynomial.coeff_X, hn, eq_comm]

private theorem differentialEqAevalAeval (u v : F) (δ : (subringInProof_4 F)[X] → (subringInProof_4 F)[X]) (haddImpl : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (chartImpl u v Q) =
      ∑ j, chartImpl u v (MvPolynomial.pderiv j Q) * δ (chartImpl u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, haddImpl, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem chartEqPolynomial_3 (u v : F) :
    chartImpl u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [chartImpl]

private theorem chartEqPolynomial_2 (u v : F) : chartImpl u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [chartImpl]

private theorem chartEqPolynomial (u v : F) :
    chartImpl u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [chartImpl]

private theorem chartIdentity_7 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    natDegreeBound 0 (chartImpl u v Q) = chartImpl u v (MvPolynomial.pderiv 0 Q) := by
  rw [differentialEqAevalAeval u v (natDegreeBound 0) (matrixNegRight 0) (mulEqEval 0) (fun c => by simp [polynomialIdentity_13]),
    Fin.sum_univ_three, chartEqPolynomial_3, chartEqPolynomial_2, chartEqPolynomial]
  simp [matrixNegRight, mulEqEval, polynomialIdentity_13, polynomialEqZero, MvPolynomial.pderiv_X]

private theorem chartIdentity_9 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    natDegreeBound 1 (chartImpl u v Q) = chartImpl u v (MvPolynomial.pderiv 2 Q) := by
  rw [differentialEqAevalAeval u v (natDegreeBound 1) (matrixNegRight 1) (mulEqEval 1) (fun c => by simp [polynomialIdentity_13]),
    Fin.sum_univ_three, chartEqPolynomial_3, chartEqPolynomial_2, chartEqPolynomial]
  simp [matrixNegRight, mulEqEval, polynomialIdentity_13, polynomialEqZero, MvPolynomial.pderiv_X]

private theorem derivativeEqPolynomial (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (chartImpl u v Q) = Polynomial.C (MvPolynomial.C u) * chartImpl u v
        (MvPolynomial.pderiv 0 Q) +
      chartImpl u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * chartImpl u v
          (MvPolynomial.pderiv 2 Q) := by
  rw [differentialEqAevalAeval u v derivative (fun a b => derivative_add) (fun a b => derivative_mul)
      (fun c => derivative_C),
    Fin.sum_univ_three, chartEqPolynomial_3, chartEqPolynomial_2, chartEqPolynomial]
  simp
  ring

private theorem valueEqMvPolynomial_2 (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    valueImpl (lift L (chartImpl u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold valueImpl lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [chartImpl, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [chartImpl]

private theorem valueEqAlgebraMap_5 (L : Type) [Field L] [Algebra F L] (k : F) (H : (subringInProof_4 F)[X])
    (x y z : L) :
    valueImpl (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
        algebraMap F L k * valueImpl (lift L H) x y z := by
  unfold valueImpl lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem valueIdentity_25 (L : Type) [Field L] [Algebra F L] (A B : (subringInProof_4 F)[X]) (x y z : L) :
    valueImpl (lift L (A + B)) x y z = valueImpl (lift L A) x y z + valueImpl (lift L B) x y z := by
  unfold valueImpl lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem valueDistinct {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : Smooth N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    valueImpl (lift _ (natDegreeBound 0 (existsMatrixFull G u v))) x y z ≠ 0 ∨ valueImpl (lift _ (natDegreeBound 1 (existsMatrixFull G u v))) x y z ≠ 0 ∨
      valueImpl (lift _ (derivative (existsMatrixFull G u v))) x y z ≠ 0 := by
  obtain ⟨P, hPdef⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have hRangeNotMem : ∀ i : Fin 2, natDegreeBound i (existsMatrixFull G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * natDegreeBound i (chartImpl u v G) := by
    intro i
    rw [existsMatrixFull, mulEqEval, polynomialIdentity_13, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [hPdef] using congrFun h 1
    have hx : x = 0 := by simpa [hPdef, hy] using congrFun h 0
    have hz : z = 0 := by simpa [hPdef, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra hNeInProof
  simp only [not_or, not_not] at hNeInProof
  obtain ⟨e0, e1, e2⟩ := hNeInProof
  rw [hRangeNotMem, valueEqAlgebraMap_5, chartIdentity_7, valueEqMvPolynomial_2, ← hPdef, mul_eq_zero,
      or_iff_right hk] at e0
  rw [hRangeNotMem, valueEqAlgebraMap_5, chartIdentity_9, valueEqMvPolynomial_2, ← hPdef, mul_eq_zero,
      or_iff_right hk] at e1
  rw [existsMatrixFull, derivative_mul, derivative_C, zero_mul, zero_add, valueEqAlgebraMap_5, derivativeEqPolynomial,
    valueIdentity_25, valueIdentity_25, valueEqAlgebraMap_5, valueEqAlgebraMap_5, valueEqMvPolynomial_2,
        valueEqMvPolynomial_2,
    valueEqMvPolynomial_2, ← hPdef, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have hallImpl : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (hallImpl i)

end ExplicitBounds.CurveHeights.SmoothEtaleChart
