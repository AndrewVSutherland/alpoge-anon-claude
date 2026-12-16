module
public import P.EntropyEstimates.ShiftedEntropyInequality.CoeffGtIdentity
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Polynomial Finset
open scoped BigOperators Matrix

noncomputable section

namespace ArtinLSeries.Filter.ChooseMulSuccEqEqOfInfiniteEvalEqTheory

def singleIdentity_2 (p q : ℝ[X]) : Polynomial ℝ[X] := q.map (C : ℝ →+* ℝ[X]) * Polynomial.C p

theorem singleIdentityEqCoeff (p q : ℝ[X]) (i j : ℕ) : ((singleIdentity_2 p q).coeff j).coeff i = p.coeff i * q.coeff j := by
  rw [singleIdentity_2, coeff_mul_C, coeff_map, coeff_C_mul, mul_comm]

theorem singleIdentityIdentity_16 (p p' q q' : ℝ[X]) : singleIdentity_2 (p * p') (q * q') = singleIdentity_2 p q * singleIdentity_2 p' q' := by
  simp only [singleIdentity_2, Polynomial.map_mul, map_mul]
  ring

theorem finProdFinEquivIdentity_2 (p q : ℝ[X]) (n : ℕ) : singleIdentity_2 (p ^ n) (q ^ n) = singleIdentity_2 p q ^ n := by
  simp only [singleIdentity_2, Polynomial.map_pow, map_pow]
  ring

theorem singleIdentityEqMul_2 (a b : ℝ) : singleIdentity_2 (C a) (C b) = C (C (a * b)) := by
  simp only [singleIdentity_2, map_C, map_mul]
  ring

def optionEquivLeftEqAeval_2 (σ τ : ℝ) : Polynomial ℝ[X] →+* ℝ := (evalRingHom σ).comp (evalRingHom (C τ))

theorem singleIdentityEqEval (σ τ : ℝ) (p q : ℝ[X]) : optionEquivLeftEqAeval_2 σ τ (singleIdentity_2 p q) = p.eval σ * q.eval τ := by
  simp only [optionEquivLeftEqAeval_2, singleIdentity_2, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_C, eval_map,
    eval₂_at_apply]
  ring

theorem aIdentity_127 (σ τ a : ℝ) : optionEquivLeftEqAeval_2 σ τ (C (C a)) = a := by
  simp [optionEquivLeftEqAeval_2]

theorem polynomialIdentity_110 (σ τ : ℝ) : optionEquivLeftEqAeval_2 σ τ polynomialInProof_45 = FInProof σ τ := by
  simp [optionEquivLeftEqAeval_2, polynomialInProof_45, FInProof]
  ring

theorem mvPolynomialIdentity_4 {P Q : Polynomial ℝ[X]} (h : ∀ σ τ, optionEquivLeftEqAeval_2 σ τ P = optionEquivLeftEqAeval_2 σ τ Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Polynomial.C_injective (R := ℝ)))
  rintro _ ⟨τ, rfl⟩
  exact Polynomial.funext fun σ => h σ τ

theorem singleIdentityIdentity_14 (v : Fin 3) : polynomialInProof_45 = singleIdentity_2 (succPos v) (succPos v) + singleIdentity_2 (primrecGtUnpair_3 v) (primrecGtUnpair_3 v) :=
  mvPolynomialIdentity_4 fun σ τ => by
    rw [map_add, singleIdentityEqEval, singleIdentityEqEval, polynomialIdentity_110]
    exact ProdUnivThreeSumUnivThreeTheory.succPosIdentity v σ τ

theorem coeffGtIdentity_14 : ∑ v, C (C (coeffGt v)) * singleIdentity_2 (succPos v) (succPos v) = polynomialInProof_45 :=
  mvPolynomialIdentity_4 fun σ τ => by
    rw [map_sum, polynomialIdentity_110]
    simp only [map_mul, aIdentity_127, singleIdentityEqEval]
    exact ProdUnivThreeSumUnivThreeTheory.coeffGtIdentity_3 σ τ

def scalarColumnImage (r : ℕ) (v : Fin 3) (l : ℕ) : ℝ[X] :=
  C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * succPos v ^ (r - l) * primrecGtUnpair_3 v ^ l

theorem matrixEqScalarColumnImage (r : ℕ) (v : Fin 3) (k l : Fin (r + 1)) : matrixInProof_19 r v k l = (scalarColumnImage r v l).coeff k := rfl

theorem singleIdentityEqPolynomial (r : ℕ) (v : Fin 3) (l : ℕ) :
    singleIdentity_2 (scalarColumnImage r v l) (scalarColumnImage r v l) =
      (r.choose l : Polynomial ℝ[X]) * singleIdentity_2 (succPos v) (succPos v) ^ (r - l) * singleIdentity_2 (primrecGtUnpair_3 v) (primrecGtUnpair_3 v) ^ l := by
  rw [scalarColumnImage, singleIdentityIdentity_16, singleIdentityIdentity_16, singleIdentityEqMul_2, finProdFinEquivIdentity_2, finProdFinEquivIdentity_2, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [map_natCast]

theorem rangeEqPow_16 {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), (n.choose l : R) * x ^ (n - l) * y ^ l = (x + y) ^ n := by
  rw [add_comm x y, add_pow]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem rangeEqPow_19 {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), ((n : R) - l) * ((n.choose l : R) * x ^ (n - l) * y ^ l) =
      n * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ, Nat.add_sub_cancel, ← rangeEqPow_16 x y m, mul_sum]
    simp only [sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq m l)
    push_cast [Nat.cast_sub (by omega : l ≤ m + 1)] at h
    rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]
    push_cast
    linear_combination (-(x ^ (m - l) * x * y ^ l)) * h

theorem powEqRange_9 (r : ℕ) (v : Fin 3) :
    polynomialInProof_45 ^ r = ∑ l ∈ range (r + 1), singleIdentity_2 (scalarColumnImage r v l) (scalarColumnImage r v l) := by
  rw [singleIdentityIdentity_14 v, ← rangeEqPow_16]
  exact sum_congr rfl fun l _ => (singleIdentityEqPolynomial r v l).symm

theorem matrixIdentity_713 (r : ℕ) (v : Fin 3) : matrixInProof_19 r v * (matrixInProof_19 r v)ᵀ = matrixInProof_322 r := by
  ext i j
  show ∑ l, matrixInProof_19 r v i l * matrixInProof_19 r v j l = ((polynomialInProof_45 ^ r).coeff j).coeff i
  rw [powEqRange_9 r v, finset_sum_coeff, finset_sum_coeff, Finset.sum_range]
  simp only [singleIdentityEqCoeff, matrixEqScalarColumnImage]

theorem rangeEqSingleIdentity (r : ℕ) (v : Fin 3) :
    ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * singleIdentity_2 (scalarColumnImage r v l) (scalarColumnImage r v l) =
      C (C (r : ℝ)) * singleIdentity_2 (succPos v) (succPos v) * polynomialInProof_45 ^ (r - 1) := by
  simp only [map_sub, map_natCast]
  rw [singleIdentityIdentity_14 v, ← rangeEqPow_19]
  exact sum_congr rfl fun l _ => by rw [singleIdentityEqPolynomial]

theorem coeffGtEqPow (r : ℕ) :
    ∑ v, C (C (coeffGt v)) * ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * singleIdentity_2 (scalarColumnImage r v l) (scalarColumnImage r v l) =
      C (C (r : ℝ)) * polynomialInProof_45 ^ r := by
  simp only [rangeEqSingleIdentity]
  have e : ∀ v, C (C (coeffGt v)) * (C (C (r : ℝ)) * singleIdentity_2 (succPos v) (succPos v) * polynomialInProof_45 ^ (r - 1)) =
      (C (C (r : ℝ)) * polynomialInProof_45 ^ (r - 1)) * (C (C (coeffGt v)) * singleIdentity_2 (succPos v) (succPos v)) := fun v => by ring
  simp only [e, ← mul_sum, coeffGtIdentity_14]
  rcases r with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem coeffGtEqMatrix_2 (r : ℕ) :
    ∑ v, coeffGt v • (matrixInProof_19 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (matrixInProof_19 r v)ᵀ) = (r : ℝ) • matrixInProof_322 r := by
  ext i j
  have key := congrArg (fun P : Polynomial ℝ[X] => (P.coeff j).coeff i) (coeffGtEqPow r)
  simp only [finset_sum_coeff, coeff_C_mul, singleIdentityEqCoeff, Finset.sum_range] at key
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Eq.trans ?_ key
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [matrixEqScalarColumnImage]
  ring

end ArtinLSeries.Filter.ChooseMulSuccEqEqOfInfiniteEvalEqTheory
