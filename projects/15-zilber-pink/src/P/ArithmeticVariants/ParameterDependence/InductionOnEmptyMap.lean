module
public import P.ArithmeticVariants.ParameterDependence.MvPolynomialTotalDegreeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl

open MvPolynomial

namespace ArithmeticExplicitInequalities_2

theorem supportCoeffEqOne_3 {σ : Type} : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  unfold supportCoeff_2
  rw [support_one]
  simp

theorem boundedDegreeMvPolynomial_2 {σ : Type} : Arithmetic.V.EffectiveForm.Bounded 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (supportCoeffEqOne_3 (σ := σ)).le
  simp only [supportCoeff_2] at h
  exact h

theorem boundedDegree_3 (hM : MvPolynomialSupportCoeffCondition) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : Arithmetic.V.EffectiveForm.Bounded g P) (hQ : Arithmetic.V.EffectiveForm.Bounded h Q) :
    Arithmetic.V.EffectiveForm.Bounded (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := hM P Q
  have hP2 : supportCoeff_2 P ≤ 2 ^ g := hP.2
  have hQ2Impl : supportCoeff_2 Q ≤ 2 ^ h := hQ.2
  show supportCoeff_2 (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 hQ2Impl)

end ArithmeticExplicitInequalities_2

open ArithmeticExplicitInequalities_2 in
theorem inductionOnEmptyMap : MvPolynomialSupportCoeffCondition → MvPolynomialArithmeticCondition := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (boundedDegreeMvPolynomial_2 (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact boundedDegree_3 hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl
