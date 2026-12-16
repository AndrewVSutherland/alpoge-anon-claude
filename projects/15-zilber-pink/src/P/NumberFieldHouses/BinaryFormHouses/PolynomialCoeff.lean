import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

private lemma aevalEqPolynomial_9 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = polynomialInProof_7 G := by
  rw [polynomialInProof_7, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma renameEqG_2 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have hidImpl : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hidImpl, rename_id_apply]

private lemma polynomialEqRename_2 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (polynomialInProof_7 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (aevalEqPolynomial_9 G)

private lemma evalEqCoeff_12 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ existsDenCast hNeInProof
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem polynomialCoeff_2 : CharZeroMvPolynomialCondition_23 := by
  intro K _ _ q G hG hsq h01Impl
  have hH := polynomialEqRename_2 hG
  have hc : (polynomialInProof_7 G).coeff q ≠ 0 := by
    rw [← evalEqCoeff_12, hH]
    rw [rangeCoeff, ← renameEqG_2 G, eval_rename] at h01Impl
    convert h01Impl using 3
    funext i
    fin_cases i <;> simp
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    simp [rangeCoeff] at h01Impl
  have hle : (polynomialInProof_7 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hG0Impl).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [polynomialInProof_7] using h
  have hdegImpl : (polynomialInProof_7 G).natDegree = q := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨hdegImpl, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have rEqZero : polynomialInProof_7 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← hdegImpl, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0, Polynomial.natDegree_mul hp0 hp0]
  have hprodImpl : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      renameEqG_2]
  have hunit := (hsq _ ⟨_, hprodImpl⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [renameEqG_2] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map (aeval ![Polynomial.X, (1 : Polynomial K)])

end Arithmetic.BinaryForms
