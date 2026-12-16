module
public import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCompletionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.CompletionCondition

open MvPolynomial

namespace MatrixMvPolynomialCondition_32

variable {K : Type} [Field K] {n : ℕ}

theorem mvPolynomialEqSum_16 (A B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    mvPolynomialInProof_108 B (∑ j, C (A i j) * X j) = ∑ k, C ((A * B) i k) * X k := by
  simp only [mvPolynomialInProof_108, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

theorem mvPolynomialIdentity_475 (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    mvPolynomialInProof_108 B (mvPolynomialInProof_108 A f) = mvPolynomialInProof_108 (A * B) f := by
  change (mvPolynomialInProof_108 B).comp (aeval fun i => ∑ j, C (A i j) * X j) f = _
  rw [comp_aeval]
  simp only [mvPolynomialEqSum_16]
  rfl

theorem mvPolynomialEqF_7 (f : MvPolynomial (Fin n) K) : mvPolynomialInProof_108 1 f = f := by
  have h : (fun i : Fin n => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply, apply_ite C, ite_mul]
  change aeval _ f = f
  rw [h, aeval_X_left_apply]

theorem mvPolynomialIsHomogeneous_78 (A : Matrix (Fin n) (Fin n) K) {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : (mvPolynomialInProof_108 A f).IsHomogeneous m := by
  have h := hf.aeval (fun i => ∑ j, C (A i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at h

theorem aevalIdentity_661 (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) (L : Type) [Field L]
    [Algebra K L] (t : Fin n → L) :
    aeval t (mvPolynomialInProof_108 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f := by
  rw [mvPolynomialInProof_108, comp_aeval_apply]
  simp [map_sum, aeval_X]

theorem evalEqCoeff_26 {h : MvPolynomial (Fin n) K} {m : ℕ} (hh : h.IsHomogeneous m) (i : Fin n) :
    eval (Pi.single i 1) h = h.coeff (Finsupp.single i m) := by
  rw [eval_eq']
  have hprodImpl : ∀ d : Fin n →₀ ℕ, ∏ j, (Pi.single i (1 : K) : Fin n → K) j ^ d j =
      if ∀ j, j ≠ i → d j = 0 then 1 else 0 := by
    intro d
    split_ifs with hd
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hd j hj]
    · obtain ⟨j, hj⟩ := not_forall.mp hd
      obtain ⟨hj, hdj⟩ := Classical.not_imp.mp hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hdj])
  simp only [hprodImpl, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Finsupp.single i m)]
  · refine ite_eq_left_iff.mpr fun hn => absurd ?_ hn
    intro j hj
    simp [Ne.symm hj]
  · intro d hd hNeInProof
    refine ite_eq_right_iff.mpr fun hallImpl => (hNeInProof ?_).elim
    have hdi : d = Finsupp.single i (d i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Ne.symm hj, hallImpl j hj]
    have hdegImpl := hh (mem_support_iff.mp hd)
    rw [hdi, Finsupp.weight_single] at hdegImpl
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdegImpl
    rw [hdi, hdegImpl]
  · intro hm
    rw [notMem_support_iff.mp hm, ite_self]

end MatrixMvPolynomialCondition_32

open MatrixMvPolynomialCondition_32 in
theorem aevalIdentitySingle : MatrixMvPolynomialCondition_32 := by
  intro K _ n A B f
  refine ⟨mvPolynomialIdentity_475 A B f, mvPolynomialEqF_7 f, fun m hf => mvPolynomialIsHomogeneous_78 A hf,
    fun L _ _ t => aevalIdentity_661 A f L t, fun m h hf => ?_⟩
  have he := aevalIdentity_661 A f K (Pi.single ⟨0, h⟩ 1)
  rw [← evalEqCoeff_26 (mvPolynomialIsHomogeneous_78 A hf), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simpa [Pi.single_apply] using he

end Arithmetic.TangentFormHeights.CompletionCondition
