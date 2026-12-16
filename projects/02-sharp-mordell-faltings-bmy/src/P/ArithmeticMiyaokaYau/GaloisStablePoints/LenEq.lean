import P.BombieriLangHeights.SearchProcedures.Option

noncomputable section

namespace Arithmetic.EffectiveFormImpl.PderivMonomialNatAbsNegTheory

open MvPolynomial
open scoped Classical

variable {σ τ : Type}

def lengthInProof (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem primrecEqTotalDegree (p : MvPolynomial σ ℤ) : primrecInProof_2 p = p.totalDegree + lengthInProof p := rfl

theorem len_eqImpl (p : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    lengthInProof p = ∑ m ∈ S, (p.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm]; rfl

theorem addIdentity_181 (p q : MvPolynomial σ ℤ) : lengthInProof (p + q) ≤ lengthInProof p + lengthInProof q := by
  rw [len_eqImpl (p + q) support_add, len_eqImpl p (S := p.support ∪ q.support) Finset.subset_union_left,
    len_eqImpl q (S := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem lenEqSupportEq (p : MvPolynomial σ ℤ) : lengthInProof (-p) = lengthInProof p := by
  rw [len_eqImpl (-p) (S := p.support) (by rw [support_neg])]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, Int.natAbs_neg]

theorem subLeAdd_20 (p q : MvPolynomial σ ℤ) : lengthInProof (p - q) ≤ lengthInProof p + lengthInProof q := by
  rw [sub_eq_add_neg, ← lenEqSupportEq q]
  exact addIdentity_181 _ _

theorem monomialEqNatAbs_4 (m : σ →₀ ℕ) (a : ℤ) : lengthInProof (monomial m a) = a.natAbs := by
  rw [len_eqImpl _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem sumBound_226 {κ : Type} (S : Finset κ) (f : κ → MvPolynomial σ ℤ) : lengthInProof (∑ i ∈ S, f i) ≤ ∑ i ∈ S, lengthInProof (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [lengthInProof]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (addIdentity_181 _ _).trans (Nat.add_le_add_left ih _)

theorem mvPolynomialEqOne_24 (i : σ) : lengthInProof (X i : MvPolynomial σ ℤ) = 1 := monomialEqNatAbs_4 _ _

theorem mvPolynomialEqOne_29 (i j : σ) : lengthInProof (X i * X j : MvPolynomial σ ℤ) = 1 := by
  rw [X, X, monomial_mul_monomial, monomialEqNatAbs_4]
  rfl

theorem renameBound_3 (f : σ → τ) (p : MvPolynomial σ ℤ) : lengthInProof (rename f p) ≤ lengthInProof p := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact (sumBound_226 _ _).trans (Finset.sum_le_sum fun m _ => by rw [rename_monomial, monomialEqNatAbs_4])

theorem primrecBound (f : σ → τ) (p : MvPolynomial σ ℤ) : primrecInProof_2 (rename f p) ≤ primrecInProof_2 p :=
  Nat.add_le_add (totalDegree_rename_le f p) (renameBound_3 f p)

theorem pderivLeTotalDegree_10 (i : σ) (p : MvPolynomial σ ℤ) : lengthInProof (pderiv i p) ≤ lengthInProof p * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (sumBound_226 _ _).trans ?_
  rw [lengthInProof, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, monomialEqNatAbs_4, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i m).trans (le_totalDegree hm))

theorem primrecBound_4 (p q : MvPolynomial σ ℤ) : primrecInProof_2 (p - q) ≤ primrecInProof_2 p + primrecInProof_2 q := by
  have h1 := totalDegree_sub p q
  have h2 := subLeAdd_20 p q
  rw [primrecEqTotalDegree, primrecEqTotalDegree, primrecEqTotalDegree]
  omega

theorem primrecIdentity (i : σ) : primrecInProof_2 (X i : MvPolynomial σ ℤ) = 2 := by rw [primrecEqTotalDegree, totalDegree_X, mvPolynomialEqOne_24]

theorem primrecBound_2 (i j : σ) : primrecInProof_2 (X i * X j : MvPolynomial σ ℤ) ≤ 3 := by
  have h := totalDegree_mul (X i : MvPolynomial σ ℤ) (X j)
  rw [totalDegree_X, totalDegree_X] at h
  rw [primrecEqTotalDegree, mvPolynomialEqOne_29]
  omega

end Arithmetic.EffectiveFormImpl.PderivMonomialNatAbsNegTheory
