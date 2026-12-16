import P.AbcPolynomialMethod.FinalStage.SupportCoeff
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ExplicitBounds.JacobianCriterionHeights.SupportTsubTsubApplyTheory_2
open MvPolynomial

namespace SupportTsubTsubApplyTheory_3

variable {σ : Type}

theorem supportCoeffEqCoeff_2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    ExplicitBounds.supportCoeff P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold ExplicitBounds.supportCoeff
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem supportCoeffEqZero : ExplicitBounds.supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by
  simp [ExplicitBounds.supportCoeff]

theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : ExplicitBounds.supportCoeff (P + Q) ≤ ExplicitBounds.supportCoeff P + ExplicitBounds.supportCoeff Q :=
    by
  classical
  rw [supportCoeffEqCoeff_2 (P + Q) (P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_2 P (P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_2 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem supportCoeffBound {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ExplicitBounds.supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ExplicitBounds.supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : ExplicitBounds.supportCoeff (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeffEqZero]
  · simp [ExplicitBounds.supportCoeff, support_monomial, hc]

theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : ExplicitBounds.supportCoeff (P * Q) ≤ ExplicitBounds.supportCoeff P * ExplicitBounds.supportCoeff Q :=
    by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound _ _).trans ?_
  unfold ExplicitBounds.supportCoeff
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, supportCoeffLeNatAbs, Int.natAbs_mul]

theorem supportCoeffEqOne : ExplicitBounds.supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', supportCoeffLeNatAbs]
  rfl

theorem supportCoeffBound_5 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ExplicitBounds.supportCoeff (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ExplicitBounds.supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqOne]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (n : ℕ) : ExplicitBounds.supportCoeff (P ^ n) ≤ ExplicitBounds.supportCoeff P ^ n := by
  simpa using supportCoeffBound_5 (Finset.range n) fun _ => P

theorem totalDegreeBound (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem pderivEqZero (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem supportCoeffLeTotalDegree (P : MvPolynomial σ ℤ) (i : σ) :
    ExplicitBounds.supportCoeff (pderiv i P) ≤ P.totalDegree * ExplicitBounds.supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (totalDegreeBound P ha i)

variable {τ : Type}

end SupportTsubTsubApplyTheory_3

end ExplicitBounds.JacobianCriterionHeights.SupportTsubTsubApplyTheory_2
