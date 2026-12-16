import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

private def submoduleInProof_3 (n : ℕ) (P : (subringInProof_4 F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

private theorem valueEqZero_103 (n : ℕ) : submoduleInProof_3 n (0 : (subringInProof_4 F)[X]) :=
  ⟨by simp, fun i _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private theorem depInProof_22 {n : ℕ} {P Q : (subringInProof_4 F)[X]} (hP : submoduleInProof_3 n P) (hQ : submoduleInProof_3 n Q) : submoduleInProof_3 n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

private theorem submoduleNatDegree_2 {n : ℕ} {P : (subringInProof_4 F)[X]} (c : subringInProof_4 F) (hc : c.IsHomogeneous 0) (hP : submoduleInProof_3 n P) :
    submoduleInProof_3 n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

private theorem submoduleInProof_176 {m n : ℕ} {P Q : (subringInProof_4 F)[X]} (hP : submoduleInProof_3 m P) (hQ : submoduleInProof_3 n Q) :
    submoduleInProof_3 (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem singleEqInr : submoduleInProof_3 0 (1 : (subringInProof_4 F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

private theorem submoduleInProof_224 {n : ℕ} {P : (subringInProof_4 F)[X]} (hP : submoduleInProof_3 n P) (k : ℕ) : submoduleInProof_3 (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact singleEqInr
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact submoduleInProof_176 ih hP

private theorem submodulePolynomial_3 : submoduleInProof_3 1 (Polynomial.X : (subringInProof_4 F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

private theorem submodulePolynomial_5 (A c : subringInProof_4 F) (hA : A.IsHomogeneous 1) (hc : c.IsHomogeneous 0) :
    submoduleInProof_3 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

private theorem submodulePolynomial_2 (u : F) : submoduleInProof_3 1
    (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  submodulePolynomial_5 _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem submodulePolynomial_8 (v : F) : submoduleInProof_3 1 (Polynomial.C (MvPolynomial.X 1) + Polynomial.C
    (MvPolynomial.C v) * Polynomial.X) :=
  submodulePolynomial_5 _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem chartEqPolynomial_4 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    chartImpl u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s
          0 * Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s
            2) := by
  rw [chartImpl, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem submoduleChart_5 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    submoduleInProof_3 (s 0 + s 1 + s 2) (chartImpl u v (MvPolynomial.monomial s c)) := by
  rw [chartEqPolynomial_4]
  refine submoduleNatDegree_2 _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := submoduleInProof_176 (submoduleInProof_176 (submoduleInProof_224 (submodulePolynomial_2 u) (s 0)) (submoduleInProof_224 submodulePolynomial_3 (s 1)))
    (submoduleInProof_224 (submodulePolynomial_8 v) (s 2))
  simpa only [mul_one] using h

private theorem chartEqMvPolynomial (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (chartImpl u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (submoduleInProof_224 (submodulePolynomial_2 u) (s 0)).1
  have h1 := (submoduleInProof_224 (submodulePolynomial_3 (F := F)) (s 1)).1
  have h2 := (submoduleInProof_224 (submodulePolynomial_8 v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (submodulePolynomial_2 u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (submodulePolynomial_8 v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [chartEqPolynomial_4, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add,
      mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow,
    map_mul, map_pow]

theorem chartSupport {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) : SubfieldWittVectorCondition 1 N (existsMatrixFull G u v) := by
  classical
  have hsum : chartImpl u v G = ∑ s ∈ G.support, chartImpl u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have hdegImpl : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : submoduleInProof_3 N (chartImpl u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (submoduleInProof_3 N) (fun _ _ => depInProof_22) (valueEqZero_103 N) fun s hs => ?_
    rw [← hdegImpl s hs]
    exact submoduleChart_5 u v s _
  have hlead : (chartImpl u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← hdegImpl s hs, chartEqMvPolynomial]
  have hM : submoduleInProof_3 N (existsMatrixFull G u v) := submoduleNatDegree_2 _ (MvPolynomial.isHomogeneous_C _ _) hW
  have honeImpl : (existsMatrixFull G u v).coeff N = 1 := by
    rw [existsMatrixFull, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hnatImpl : (existsMatrixFull G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [honeImpl]; exact one_ne_zero)
  refine ⟨?_, hnatImpl, fun i hi => ?_⟩
  · show (existsMatrixFull G u v).leadingCoeff = 1
    rw [leadingCoeff, hnatImpl, honeImpl]
  · rw [one_mul]
    exact hM.2 i hi

end ExplicitBounds.CurveHeights.SmoothEtaleChart
