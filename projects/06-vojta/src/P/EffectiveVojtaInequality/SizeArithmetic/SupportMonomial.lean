module
public import P.EffectiveVojtaInequality.SizeArithmetic.MonicEvalCondition

@[expose] public section

open MvPolynomial

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl

variable {σ : Type}

theorem supportEqCoeff_3 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

theorem supportBound_3 (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      (∑ a ∈ P.support, (P.coeff a).natAbs) + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        supportEqCoeff_3 MvPolynomial.support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _
    _ = (∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs) +
          ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs := Finset.sum_add_distrib
    _ = (∑ a ∈ P.support, (P.coeff a).natAbs) + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [← supportEqCoeff_3 Finset.subset_union_left,
          ← supportEqCoeff_3 Finset.subset_union_right]

theorem supportBound_9 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportBound_3 _ _).trans (Nat.add_le_add_left ih _)

theorem monomialEqNatAbs_3 (m : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial m c).support, ((monomial m c).coeff a).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · simp [MvPolynomial.support_monomial, hc]

theorem mulEqSupport_5 (P Q : MvPolynomial σ ℤ) :
    P * Q = ∑ x ∈ P.support, ∑ y ∈ Q.support, monomial (x + y) (P.coeff x * Q.coeff y) := by
  conv_lhs => rw [P.as_sum, Q.as_sum]
  rw [Finset.sum_mul_sum]
  simp_rw [MvPolynomial.monomial_mul_monomial]

theorem supportMonomial_36 : MvPolynomialSupportCondition_5 := by
  intro σ P Q
  rw [mulEqSupport_5 P Q]
  calc _ ≤ ∑ x ∈ P.support, ∑ a ∈ (∑ y ∈ Q.support,
          monomial (x + y) (P.coeff x * Q.coeff y)).support,
          ((∑ y ∈ Q.support, monomial (x + y) (P.coeff x * Q.coeff y)).coeff a).natAbs :=
        supportBound_9 _ _
    _ ≤ ∑ x ∈ P.support, ∑ y ∈ Q.support, (P.coeff x * Q.coeff y).natAbs :=
        Finset.sum_le_sum fun x _ => (supportBound_9 _ _).trans_eq
          (Finset.sum_congr rfl fun y _ => monomialEqNatAbs_3 _ _)
    _ = _ := by simp_rw [Int.natAbs_mul, Finset.sum_mul_sum]

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
