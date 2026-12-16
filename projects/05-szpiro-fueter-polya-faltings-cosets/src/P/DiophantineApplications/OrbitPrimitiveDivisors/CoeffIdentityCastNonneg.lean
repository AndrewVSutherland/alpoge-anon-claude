module

public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open MvPolynomial FormMvPolynomialHomogeneousFormData IsHomogeneousSquarefreeCondition

variable {F : Type} [Field F]

private theorem natDegreeLeTotalDegree_9 (P : MvPolynomial (Fin 2) F) :
    (pNeTotalDegree P).natDegree ≤ P.totalDegree := by
  rw [supportIdentity_21]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  simp [Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem coeffIdentity_321 {n : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous n) (k : ℕ) :
    (pNeTotalDegree P).coeff k = 0 ∨ ∃ m, (pNeTotalDegree P).coeff k = P.coeff m := by
  rw [supportIdentity_21, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : ∃ m ∈ P.support, m 0 = k
  · obtain ⟨m, hm, rfl⟩ := h
    refine Or.inr ⟨m, ?_⟩
    rw [Finset.sum_eq_single m (fun m' hm' hNeInProof => ite_eq_right fun h0 => hNeInProof ?_) (absurd hm),
      ite_eq_left rfl]
    have h1 := hP (mem_support_iff.mp hm)
    have h2 := hP (mem_support_iff.mp hm')
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h1 h2
    ext i
    fin_cases i <;> simp <;> omega
  · exact Or.inl (Finset.sum_eq_zero fun m hm => ite_eq_right fun h' => h ⟨m, hm, h'.symm⟩)

theorem coeffIdentityCastNonneg : NumberFieldMvPolynomialCondition_87 := by
  intro g n F _ _ P hP hB
  refine ⟨(natDegreeLeTotalDegree_9 P).trans hB.1, fun k => ?_⟩
  rcases coeffIdentity_321 hP k with h | ⟨m, h⟩
  · rw [h, valueEqZero_19]
    exact Nat.cast_nonneg g
  · rw [h]
    exact hB.2 m

end Corollaries.EffectiveNumberFieldBounds
