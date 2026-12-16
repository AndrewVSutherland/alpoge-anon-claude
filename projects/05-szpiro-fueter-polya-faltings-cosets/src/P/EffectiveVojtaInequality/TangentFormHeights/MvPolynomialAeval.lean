module
public import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCompletionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.CompletionCondition

open MvPolynomial

namespace IsAlgClosedMvPolynomialCondition_4

theorem finSuccEquivEqAeval_2 {K L : Type} [Field K] [Field L] [Algebra K L] {q : ℕ}
    (f : MvPolynomial (Fin (q + 1)) K) (t : Fin q → L) (T : L) :
    ((finSuccEquiv K q f).map (aeval t).toRingHom).eval T = aeval (Fin.cons T t) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [finSuccEquiv_apply]
  | add p r hp hr => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hr]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, finSuccEquiv_X_zero, Polynomial.map_X,
        Polynomial.eval_X, aeval_X, Fin.cons_zero]
    · simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, finSuccEquiv_X_succ, Polynomial.map_C,
        Polynomial.eval_C, aeval_X, Fin.cons_succ]
      exact congrArg _ (aeval_X t j)

theorem mvPolynomialLeE {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) : (finSuccEquiv K q f).natDegree ≤ m := by
  by_cases h0 : f = 0
  · simp [h0]
  rw [Polynomial.natDegree_le_iff_degree_le, degree_finSuccEquiv h0, ← hf.totalDegree h0]
  exact_mod_cast degreeOf_le_totalDegree f 0

theorem finSuccEquivEqOne {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) (h1 : f.coeff (Finsupp.single 0 m) = 1) : (finSuccEquiv K q f).coeff m = 1 := by
  ext s
  rw [finSuccEquiv_coeff_coeff, coeff_one]
  by_cases hs : s = 0
  · subst hs
    simp [Finsupp.cons_zero_eq_single_zero, h1]
  · rw [ite_eq_right_iff.2 (fun h => absurd h.symm hs)]
    by_contra hNeInProof
    have hw := hf hNeInProof
    rw [show (Finsupp.weight (1 : Fin (q + 1) → ℕ)) = Finsupp.degree from Finsupp.degree_eq_weight_one.symm,
      Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hw
    simp only [Finsupp.cons_zero, Finsupp.cons_succ] at hw
    have hpos : 0 < ∑ i, s i := by
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra hallImpl
        exact hs (Finsupp.ext fun i => not_not.1 fun h => hallImpl ⟨i, h⟩)
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.single_le_sum (by simp) (Finset.mem_univ i))
    omega

end IsAlgClosedMvPolynomialCondition_4

open IsAlgClosedMvPolynomialCondition_4 in
theorem mvPolynomialAeval_38 : IsAlgClosedMvPolynomialCondition_4 := by
  intro K L _ _ _ _ q m f g hm hf hf1 hg t ht
  set φ : MvPolynomial (Fin q) K →+* L := (aeval t).toRingHom with hφ
  have monicInProof_34 : (finSuccEquiv K q f).Monic := by
    have hc := finSuccEquivEqOne hf hf1
    have hd : (finSuccEquiv K q f).natDegree = m :=
      le_antisymm (mvPolynomialLeE hf)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]
  have finiteDimensionalInProof_43 : ((finSuccEquiv K q f).map φ).natDegree = m := by
    rw [monicInProof_34.natDegree_map]
    exact le_antisymm (mvPolynomialLeE hf)
      (Polynomial.le_natDegree_of_ne_zero (by rw [finSuccEquivEqOne hf hf1]; exact one_ne_zero))
  have hFEqSubfield : ((finSuccEquiv K q f).map φ).Monic := monicInProof_34.map φ
  have differentiableAtInProof_33 : ((finSuccEquiv K q g).map φ).natDegree ≤ m :=
    (Polynomial.natDegree_map_le).trans (mvPolynomialLeE hg)
  have hres : ((finSuccEquiv K q f).map φ).resultant ((finSuccEquiv K q g).map φ)
      ((finSuccEquiv K q f).map φ).natDegree m = 0 := by
    rw [finiteDimensionalInProof_43, Polynomial.resultant_map_map]
    exact ht
  rw [Polynomial.resultant_eq_prod_eval _ _ _ differentiableAtInProof_33 (IsAlgClosed.splits _), hFEqSubfield.leadingCoeff, one_pow,
    one_mul, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hres
  obtain ⟨T, hT, hExpIdentity_3⟩ := hres
  refine ⟨T, ?_, ?_⟩
  · rw [← finSuccEquivEqAeval_2]
    exact ((Polynomial.mem_roots hFEqSubfield.ne_zero).1 hT)
  · rw [← finSuccEquivEqAeval_2]
    exact hExpIdentity_3

end Arithmetic.TangentFormHeights.CompletionCondition
