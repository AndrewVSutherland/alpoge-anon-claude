module
public import P.SmallPlaneModels.ChartEquations.Arithmetic

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

private lemma algebraMapEqR_3 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r + 1) :
    (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).Monic ∧
      (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree = r := by
  have hle : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree ≤ r :=
    (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le B).trans (by omega))
  have hc : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).coeff r = 1 := by
    rw [coeff_C_mul, coeff_derivative, show B.coeff (r + 1) = 1 by rw [← hr]; exact hB,
      one_mul, show ((r : R) + 1) = algebraMap ℚ R (r + 1) by simp, ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one r hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

theorem matrixCharpolyMonic (r : ℕ) (B : R[X]) : (matrixCharpoly_2 r B).Monic :=
  Matrix.charpoly_monic _

theorem matrixCharpolyEqR [Nontrivial R] (r : ℕ) (B : R[X]) : (matrixCharpoly_2 r B).natDegree = r := by
  rw [matrixCharpoly_2, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem matrixCharpolyEqFactorial [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) : (matrixCharpoly r B).Monic ∧ (matrixCharpoly r B).natDegree = r.factorial := by
  induction r generalizing B with
  | zero => simp [matrixCharpoly]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (matrixCharpolyMonic r B) (matrixCharpolyEqR r B)
    rw [matrixCharpoly]
    refine ⟨h1.comp hB (by omega), ?_⟩
    rw [natDegree_comp_eq_of_mul_ne_zero (by simp [h1.leadingCoeff, hB.leadingCoeff]), h2, hr,
      Nat.factorial_succ, mul_comm]

theorem matrixCharpolyIdentity_4 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic) (hr : B.natDegree = r + 1)
    (f : R →+* S) : matrixCharpoly_2 r (B.map f) = (matrixCharpoly_2 r B).map f := by
  rw [matrixCharpoly_2, matrixCharpoly_2, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← coeff_map,
    map_modByMonic f (algebraMapEqR_3 hB hr).1, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, derivative_map,
    RingHom.map_rat_algebraMap f]

theorem matrixCharpolyIdentity_2 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) : matrixCharpoly r (B.map f) = (matrixCharpoly r B).map f := by
  induction r generalizing B with
  | zero => simp [matrixCharpoly]
  | succ r ih =>
    rw [matrixCharpoly, matrixCharpoly, matrixCharpolyIdentity_4 hB hr,
      ih (matrixCharpolyMonic r B) (matrixCharpolyEqR r B), Polynomial.map_comp]

theorem succConsZeroEq [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) (i : Fin r) :
    consMatrixCharpoly r (B.map f) i = f (consMatrixCharpoly r B i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [consMatrixCharpoly, Fin.cons_zero]
      rw [matrixCharpolyIdentity_4 hB hr, matrixCharpolyIdentity_2 (matrixCharpolyMonic r B) (matrixCharpolyEqR r B),
        eval_zero_map]
    | succ i =>
      simp only [consMatrixCharpoly, Fin.cons_succ]
      rw [matrixCharpolyIdentity_4 hB hr]
      exact ih (matrixCharpolyMonic r B) (matrixCharpolyEqR r B) i

end

private lemma matrixCharpolyEqZero {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]}
    (hB : B.Monic) (hr : B.natDegree = r + 1) {b : k} (hb : (derivative B).eval b = 0) :
    (matrixCharpoly_2 r B).eval (B.eval b) = 0 := by
  obtain ⟨hD, hDr⟩ := algebraMapEqR_3 hB hr
  rw [matrixCharpoly_2, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  set D := C (algebraMap ℚ k ((r + 1 : ℚ)⁻¹)) * derivative B with discrInProof_5
  have hDb : D.eval b = 0 := by simp [discrInProof_5, hb]
  have hD1 : D ≠ 1 := fun h => by simp [h] at hDb
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h =>
    hD1 (eq_one_of_monic_natDegree_zero hD (hDr.trans h))
  refine ⟨fun i => b ^ (i : ℕ), fun h => by simpa using congr_fun h ⟨0, hr0⟩, ?_⟩
  ext j
  have hrem : ((B * X ^ (j : ℕ)) %ₘ D).eval b = B.eval b * b ^ (j : ℕ) := by
    have h := congr_arg (eval b) (modByMonic_add_div (B * X ^ (j : ℕ)) D)
    rwa [eval_add, eval_mul, hDb, zero_mul, add_zero, eval_mul, eval_pow, eval_X] at h
  have hsum : ∑ i : Fin r, b ^ (i : ℕ) * ((B * X ^ (j : ℕ)) %ₘ D).coeff i =
      B.eval b * b ^ (j : ℕ) := by
    rw [← hrem, eval_eq_sum_range' ((natDegree_modByMonic_lt _ hD hD1).trans_eq hDr),
      ← Fin.sum_univ_eq_sum_range (fun i => ((B * X ^ (j : ℕ)) %ₘ D).coeff i * b ^ i)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal,
    Pi.zero_apply]
  rw [sub_eq_zero, mul_comm]
  exact hsum.symm

theorem matrixCharpolyIdentity_3 {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (b : k)
    (hb : B.eval b = 0 ∨ (derivative (matrixCharpoly r B)).eval b = 0) :
    ∃ i, (matrixCharpoly r B).eval b = consMatrixCharpoly r B i := by
  induction r generalizing B b with
  | zero => simp [eq_one_of_monic_natDegree_zero hB hr, matrixCharpoly] at hb
  | succ r ih =>
    have hS := matrixCharpolyMonic r B
    have hMatrixZModEqZMod := matrixCharpolyEqR r B
    rw [matrixCharpoly, derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hb
    rw [matrixCharpoly, eval_comp]
    rcases hb with hb | hb | hb
    · exact ⟨0, by simp [consMatrixCharpoly, hb]⟩
    · obtain ⟨i, hi⟩ := ih hS hMatrixZModEqZMod (B.eval b) (Or.inl (matrixCharpolyEqZero hB hr hb))
      exact ⟨i.succ, by simp [consMatrixCharpoly, hi]⟩
    · obtain ⟨i, hi⟩ := ih hS hMatrixZModEqZMod (B.eval b) (Or.inr hb)
      exact ⟨i.succ, by simp [consMatrixCharpoly, hi]⟩

theorem natDegreeEqMatrixCharpoly (r : ℕ) :
    ∃ (p : ℕ → MvPolynomial (Fin r) ℚ) (a : Fin r → MvPolynomial (Fin r) ℚ),
      ∀ (F : Type) [Field F] [CharZero F] (B : F[X]), B.Monic → B.natDegree = r →
        (∀ j, (matrixCharpoly r B).coeff j = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (p j)) ∧
          ∀ i, consMatrixCharpoly r B i = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (a i) := by
  set U : (MvPolynomial (Fin r) ℚ)[X] :=
    X ^ r + ∑ i : Fin r, C (MvPolynomial.X i) * X ^ (i : ℕ) with hU
  have hdegImpl := degree_sum_fin_lt (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℚ))
  have hmonImpl : U.Monic := monic_X_pow_add hdegImpl
  have hnatImpl : U.natDegree = r := by
    rw [hU, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨fun j => (matrixCharpoly r U).coeff j, consMatrixCharpoly r U, fun F _ _ B hB hr => ?_⟩
  set f : MvPolynomial (Fin r) ℚ →+* F := (MvPolynomial.aeval (R := ℚ) fun i : Fin r => B.coeff i).toRingHom with hf
  have hmapImpl : U.map f = B := by
    conv_rhs => rw [hB.as_sum, hr]
    simp [hU, hf, Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun i => C (B.coeff i) * X ^ i)]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · conv_lhs => rw [← hmapImpl]
    rw [matrixCharpolyIdentity_2 hmonImpl hnatImpl f, coeff_map]
    rfl
  · conv_lhs => rw [← hmapImpl]
    rw [succConsZeroEq hmonImpl hnatImpl f]
    rfl

end Arithmetic.CurveReduction
