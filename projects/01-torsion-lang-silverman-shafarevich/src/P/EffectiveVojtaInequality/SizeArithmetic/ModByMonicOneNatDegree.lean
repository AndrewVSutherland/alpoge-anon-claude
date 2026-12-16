module
public import P.EffectiveVojtaInequality.SizeArithmetic.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus

section PairFilterLogUpdateCommData
open MvPolynomial

private def l1InProof {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffIdentity_7 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : l1InProof P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold l1InProof
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    l1InProof (P + Q) ≤ l1InProof P + l1InProof Q := by
  classical
  rw [coeffIdentity_7 (P + Q) (S := P.support ∪ Q.support) support_add,
    coeffIdentity_7 P Finset.subset_union_left, coeffIdentity_7 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem supportIdentity_4 {σ : Type} (P : MvPolynomial σ ℤ) : l1InProof (-P) = l1InProof P := by
  simp [l1InProof, support_neg]

private theorem monomialEqNatAbs {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : l1InProof (monomial s c) = c.natAbs := by
  classical
  rw [coeffIdentity_7 _ (S := {s}) support_monomial_subset]
  simp

private theorem mulBoundInProof_41 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    l1InProof (P * Q) ≤ l1InProof P * l1InProof Q := by
  have hz : l1InProof (0 : MvPolynomial σ ℤ) = 0 := by simp [l1InProof]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive l1InProof hz.le supportBound _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive l1InProof hz.le supportBound _ _).trans ?_
  simp only [monomial_mul_monomial, monomialEqNatAbs, Int.natAbs_mul]
  rw [l1InProof, l1InProof, Finset.sum_mul_sum]

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (b : ℕ) : Bounded b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded]

private theorem boundedDegree_111 {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : Bounded b P)
    (hc : Bounded b c) (hw : Bounded g w) : Bounded (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : l1InProof (P - c * w) ≤ l1InProof P + l1InProof c * l1InProof w := by
      rw [sub_eq_add_neg]
      exact (supportBound _ _).trans (by rw [supportIdentity_4]; exact Nat.add_le_add_left (mulBoundInProof_41 _ _) _)
    have h2 : l1InProof c * l1InProof w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : l1InProof P ≤ 2 ^ b := hP.2
    show l1InProof (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith

end PairFilterLogUpdateCommData

open Polynomial

private theorem powEqCoeff_2 {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    X ^ (k + 1) %ₘ W = X * (X ^ k %ₘ W) - C ((X ^ k %ₘ W).coeff (W.natDegree - 1)) * W := by
  set r := X ^ k %ₘ W with hr
  set c := r.coeff (W.natDegree - 1)
  have hPolynomialGtAlgebraMap : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree hPolynomialGtAlgebraMap]; exact degree_modByMonic_lt _ hW
  have hdegImpl : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree hPolynomialGtAlgebraMap, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by exact_mod_cast (by omega : W.natDegree ≤ m))),
        coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · have h1 : m = W.natDegree - 1 := by omega
      rw [← heq, ← Polynomial.leadingCoeff, hW.leadingCoeff, h1]
      simp [c]
  rw [← (modByMonic_eq_self_iff hW).mpr hdegImpl]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h

theorem modByMonicOneNatDegree : PolynomialMvPolynomialCondition_28 := by
  intro σ g k W hW hsizeInProof_2
  by_cases hW1Impl : W = 1
  · subst hW1Impl
    intro j
    simpa [modByMonic_one] using boundedDegreeMvPolynomial_3 _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact hW1Impl (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : (1 : Polynomial (MvPolynomial σ ℤ)) %ₘ W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [Bounded]
    · exact boundedDegreeMvPolynomial_3 _
  | succ k ih =>
    intro j
    rw [powEqCoeff_2 hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine boundedDegree_111 ?_ (ih _) (hsizeInProof_2 j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact boundedDegreeMvPolynomial_3 _
    · rw [coeff_X_mul]; exact ih j

end Arithmetic.V.EffectiveForm.SizeCalculus
