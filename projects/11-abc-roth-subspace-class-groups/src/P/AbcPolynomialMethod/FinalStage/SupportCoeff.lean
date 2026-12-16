import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

section

namespace ExplicitBounds
open MvPolynomial

variable {σ : Type}

def supportCoeff (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem monomialLeSum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e :=
  totalDegree_monomial_le m c

private theorem supportCoeffEqCoeff_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 support_add, supportCoeffEqCoeff_2 Finset.subset_union_left,
    supportCoeffEqCoeff_2 Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem supportCoeffIdentity (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff]

theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [supportCoeff]
  · simp [supportCoeff, support_monomial, hc]

theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff]

theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs, Int.natAbs_one]

theorem supportCoeffBound {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff (f j) :=
  Finset.le_sum_of_subadditive supportCoeff supportCoeffEqZero.le supportCoeffBound_3 s f

theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  calc supportCoeff (P * Q)
      = supportCoeff (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (supportCoeffBound _ _).trans <| Finset.sum_le_sum fun a _ =>
          (supportCoeffBound _ _).trans_eq <| by simp_rw [supportCoeffLeNatAbs]
    _ = supportCoeff P * supportCoeff Q := by
        simp_rw [supportCoeff, Finset.sum_mul_sum, Int.natAbs_mul]

theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (k : ℕ) : supportCoeff (P ^ k) ≤ supportCoeff P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem supportCoeffBound_5 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff (f j) :=
  Finset.le_prod_of_submultiplicative supportCoeff supportCoeffEqOne.le supportCoeffBound_2 s f

theorem bLePow_4 {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b :=
  (Nat.lt_pow_self hX).le

theorem supportCoeffLeNatAbs_4 (c : ℤ) : supportCoeff (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, supportCoeffLeNatAbs]

theorem supportCoeffEqOne_2 (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 :=
  supportCoeffLeNatAbs _ 1

end ExplicitBounds
