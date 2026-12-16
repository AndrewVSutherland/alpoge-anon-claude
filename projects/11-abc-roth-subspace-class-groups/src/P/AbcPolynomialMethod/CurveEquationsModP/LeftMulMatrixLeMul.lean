import P.AbcPolynomialMethod.CurveEquationsModP.ArithmeticDeductionConditionMul

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

variable {K : Type} [Field K]

private theorem coeffCAbsurd_3 {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    ArithmeticDeductionCondition a b (C c) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    simpa using h hi
  · exact absurd rfl hi

private theorem sumMemProd_14 {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, ArithmeticDeductionCondition a (b i) (f i)) : ArithmeticDeductionCondition a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffCAbsurd_3 (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (s.mem_insert_self j)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem leftMulMatrixEqCoeff {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

private theorem leftMulMatrixAdjoinRoot_2 {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (submoduleInProof_679 : ArithmeticDeductionCondition a (a * N) G) (hu : ArithmeticDeductionCondition a n u) :
    ArithmeticDeductionCondition n (N * n : ℕ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with hM
  have hentry : ∀ i j : Fin _, M i j ≠ 0 →
      ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [hM, leftMulMatrixEqCoeff] at h ⊢
    have hX : ArithmeticDeductionCondition a (a * (j : ℕ) : ℕ) ((X : K[X][X]) ^ (j : ℕ)) := by
      simpa using ArithmeticDeductionCondition.sizeLePow_6 (K := K) (a := a) 0 j
    simpa using ((ArithmeticDeductionCondition.submoduleInProof_227 hG hN submoduleInProof_679 (hu.mul hX)).1 i h)
  have hchar : ∀ i j : Fin _,
      ArithmeticDeductionCondition n (n + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hX : ArithmeticDeductionCondition n n (X : K[X][X]) := by
        simpa using ArithmeticDeductionCondition.sizeLePow_6 (K := K) (a := n) 0 1
      simpa using hX.intermediateFieldGt (coeffCAbsurd_3 fun h => by linarith [hentry i i h])
    · simpa [hij] using (coeffCAbsurd_3 fun h => by linarith [hentry i j h]).existsCharZeroIsAlgClosed
  have hsum : ∀ σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' hG).dim),
      ∑ j : Fin _, ((n : ℤ) + a * (j : ℕ) - a * (σ j : ℕ)) = (N * n : ℕ) := by
    intro σ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ fun j => (a : ℤ) * (j : ℕ), add_sub_cancel_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN, nsmul_eq_mul]
    push_cast
    ring
  change ArithmeticDeductionCondition n _ M.charmatrix.det
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (ArithmeticDeductionCondition n _) (fun _ _ => ArithmeticDeductionCondition.add) (ArithmeticDeductionCondition.aevalIff _) ?_
  intro σ _
  have hprodImpl := hsum σ ▸ sumMemProd_14 _ _ _ fun j _ => hchar (σ j) j
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hprodImpl
  · simpa [h] using hprodImpl.existsCharZeroIsAlgClosed

theorem leftMulMatrixLeMul {K : Type} [Field K] {a N n : ℕ} {G u : K[X][X]}
    (hG : G.Monic) (hN : G.natDegree = N) (submoduleInProof_679 : ArithmeticDeductionCondition a (a * N : ℕ) G)
    (hu : ArithmeticDeductionCondition a (n : ℕ) u) {i : ℕ} (hi : i ≤ N) :
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff
      (N - i)).natDegree ≤ i * n := by
  have h := leftMulMatrixAdjoinRoot_2 hG hN (by exact_mod_cast submoduleInProof_679) hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · simp [h0]
  · have e := h (N - i) h0
    push_cast [Nat.cast_sub hi] at e
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ i * n := by linarith
    exact_mod_cast key

end ExplicitBounds.CurvesImpl
