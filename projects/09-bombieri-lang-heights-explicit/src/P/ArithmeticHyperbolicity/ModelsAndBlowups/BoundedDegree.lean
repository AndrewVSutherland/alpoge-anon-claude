import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

open Polynomial

namespace Arithmetic.Hyperbolic.LeTotalDegreeMonicTheory

variable {k : Type} [Field k] {n : ℕ}

def BoundedDegreeImpl (j : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)) : Prop :=
  ∀ r, (P.coeff r).totalDegree ≤ j * (P.natDegree - r)

theorem natDegreeLeMvPolynomial {P : Polynomial (MvPolynomial (Fin n) k)} (hP : P.Monic) :
    P.natDegree ≤ ((MvPolynomial.finSuccEquiv k n).symm P).totalDegree := by
  set f := (MvPolynomial.finSuccEquiv k n).symm P
  have hf : MvPolynomial.finSuccEquiv k n f = P := by simp [f]
  have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f P.natDegree
    (by rw [hf, hP.coeff_natDegree]; exact one_ne_zero)
  rw [hf, hP.coeff_natDegree, MvPolynomial.totalDegree_one] at h
  omega

theorem coeffEqZero_96 {P : Polynomial (MvPolynomial (Fin n) k)} (r : ℕ) :
    (P.coeff r).totalDegree + r ≤ ((MvPolynomial.finSuccEquiv k n).symm P).totalDegree ∨
      P.coeff r = 0 := by
  by_cases h0 : P.coeff r = 0
  · exact Or.inr h0
  left
  set f := (MvPolynomial.finSuccEquiv k n).symm P
  have hf : MvPolynomial.finSuccEquiv k n f = P := by simp [f]
  have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f r (by rw [hf]; exact h0)
  rwa [hf] at h

theorem mvPolynomialLeNatDegree_2 {P : Polynomial (MvPolynomial (Fin n) k)} (hP : BoundedDegreeImpl 1 P) :
    ((MvPolynomial.finSuccEquiv k n).symm P).totalDegree ≤ P.natDegree := by
  set f := (MvPolynomial.finSuccEquiv k n).symm P
  have hf : MvPolynomial.finSuccEquiv k n f = P := by simp [f]
  refine Finset.sup_le fun s hs => ?_
  have hs' : (P.coeff (s 0)).coeff (Finsupp.tail s) ≠ 0 := by
    rw [← hf, MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    exact MvPolynomial.mem_support_iff.mp hs
  have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs')
  have h2 := hP (s 0)
  have h3 : s 0 ≤ P.natDegree := by
    by_contra h
    exact hs' (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp)
  have h4 : (s.sum fun _ e => e) = s 0 + ((Finsupp.tail s).sum fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp [Finsupp.tail_apply]
  change (s.sum fun _ e => e) ≤ P.natDegree
  omega

theorem boundedDegree_98 {P : Polynomial (MvPolynomial (Fin n) k)}
    (hP : ((MvPolynomial.finSuccEquiv k n).symm P).totalDegree ≤ P.natDegree) : BoundedDegreeImpl 1 P := by
  intro r
  rcases coeffEqZero_96 (P := P) r with h | h
  · omega
  · simp [h]

theorem boundedDegree_110 {Q B : Polynomial (MvPolynomial (Fin n) k)} (hQ : Q.Monic) (hB : B.Monic)
    (h : BoundedDegreeImpl 1 (Q * B)) : BoundedDegreeImpl 1 Q := by
  apply boundedDegree_98
  have hA := mvPolynomialLeNatDegree_2 h
  have hB' := natDegreeLeMvPolynomial hB
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain (by simpa using hQ.ne_zero)
    (by simpa using hB.ne_zero),
    hQ.natDegree_mul hB] at hA
  omega

theorem boundedDegreeIff_3 {j : ℕ} (hj : 0 < j) (P : Polynomial (MvPolynomial (Fin n) k)) :
    BoundedDegreeImpl j P ↔ BoundedDegreeImpl 1 (expand _ j P) := by
  constructor
  · intro h m
    rw [coeff_expand hj, natDegree_expand]
    split_ifs with hm
    · obtain ⟨r, rfl⟩ := hm
      rw [Nat.mul_div_cancel_left _ hj]
      have := h r
      rw [Nat.mul_sub] at this
      rw [one_mul, Nat.mul_comm P.natDegree j]
      omega
    · simp
  · intro h r
    have := h (j * r)
    rw [mul_comm j r, coeff_expand_mul hj, natDegree_expand, one_mul] at this
    rw [Nat.mul_sub, mul_comm j P.natDegree, mul_comm j r]
    exact this

theorem boundedDegree_121 {Q B : Polynomial (MvPolynomial (Fin n) k)} (hQ : Q.Monic)
    (hB : B.Monic)
    (h : BoundedDegreeImpl 0 (Q * B)) : BoundedDegreeImpl 0 Q := by
  set m := Q.natDegree + 1
  have hm : 0 < m := Nat.succ_pos _
  let e : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k := (MvPolynomial.expand m).toRingHom
  have hmul : BoundedDegreeImpl 1 ((Q.map e) * (B.map e)) := by
    intro r
    rw [← Polynomial.map_mul, coeff_map]
    have := h r
    simp only [zero_mul, Nat.le_zero] at this
    simp [e, MvPolynomial.totalDegree_expand, this]
  have hQ' := boundedDegree_110 (hQ.map e) (hB.map e) hmul
  intro r
  have := hQ' r
  rw [coeff_map, hQ.natDegree_map] at this
  simp only [e, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.totalDegree_expand]
    at this
  simp only [zero_mul, Nat.le_zero]
  by_contra hNeInProof
  have : m ≤ (Q.coeff r).totalDegree * m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hNeInProof)
  omega

theorem boundedDegree_74 {j : ℕ} {Q B : Polynomial (MvPolynomial (Fin n) k)} (hQ : Q.Monic)
    (hB : B.Monic)
    (h : BoundedDegreeImpl j (Q * B)) : BoundedDegreeImpl j Q := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact boundedDegree_121 hQ hB h
  rw [boundedDegreeIff_3 hj] at h ⊢
  rw [map_mul] at h
  exact boundedDegree_110 (hQ.expand hj) (hB.expand hj) h

end Arithmetic.Hyperbolic.LeTotalDegreeMonicTheory
