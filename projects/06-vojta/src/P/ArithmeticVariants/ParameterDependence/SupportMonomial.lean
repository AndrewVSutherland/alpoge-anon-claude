module
public import P.ArithmeticVariants.ParameterDependence.MvPolynomialTotalDegreeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl

open MvPolynomial

namespace MvPolynomialSupportCoeffCondition

private lemma supportCoeffEqCoeff {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold supportCoeff_2
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [supportCoeffEqCoeff (P + Q) (MvPolynomial.support_add),
    supportCoeffEqCoeff P hP, supportCoeffEqCoeff Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)

private lemma supportCoeffBound_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)

private lemma supportCoeffLeNatAbs_3 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) ≤ c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp

end MvPolynomialSupportCoeffCondition

open MvPolynomialSupportCoeffCondition in
theorem supportMonomial_29 : MvPolynomialSupportCoeffCondition := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, supportCoeff_2 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact supportCoeffLeNatAbs_3 _ _
    _ = supportCoeff_2 P * supportCoeff_2 Q := by
        rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl
