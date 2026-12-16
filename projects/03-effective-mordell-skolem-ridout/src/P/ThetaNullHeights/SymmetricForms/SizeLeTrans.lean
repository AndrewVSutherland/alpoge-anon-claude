module
public import P.ThetaNullHeights.SymmetricForms.IsWeightedHomogeneousHomogeneous
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm Fintype

namespace CharZeroCardCondition_4

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P := (boundedDegree_2 σ σ g g' P P).1 h hP

theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) := (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_4 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) := (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem boundedDegreeMvPolynomial_79 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g k : ℕ} (hq : q.natDegree ≤ k)
    (hc : ∀ i, Bounded g (q.coeff i)) : Bounded (g + k + (k + 1)) (mvPolynomialInProof_333 q) := by
  rw [mvPolynomialInProof_333, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq)]
  have h := ((boundedDegree_2 (σ ⊕ Unit) ℕ (g + k) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (k + 1))
    (fun i => (rename Sum.inl).toRingHom (q.coeff i) * X (Sum.inr ()) ^ i) fun i hi => ?_).1
  · rwa [Finset.card_range] at h
  · rw [Finset.mem_range] at hi
    exact boundedDegree_3 ((boundedDegree_2 σ (σ ⊕ Unit) g g (q.coeff i) (q.coeff i)).2.2.2.2.2.2.2.2.2.1 (hc i) Sum.inl)
      (boundedDegree (by omega) (boundedDegree_4 ((boundedDegree_2 (σ ⊕ Unit) (σ ⊕ Unit) 0 0 0 0).2.2.1 (Sum.inr ())) i))

theorem totalDegreeLeCoeff_4 {σ : Type} {g L N : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (hg : g ≤ L)
    (hN : 2 ^ L ≤ N) : P.totalDegree ≤ N ∧ ∀ a, |P.coeff a| ≤ N := by
  have h2 : 2 ^ g ≤ N := (Nat.pow_le_pow_right (by norm_num) hg).trans hN
  have hL : L < 2 ^ L := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self L | exact Nat.nLtPow L
  refine ⟨hP.1.trans (hg.trans (hL.le.trans hN)), fun a => ?_⟩
  by_cases h0 : P.coeff a = 0
  · simp [h0]
  · have ha : a ∈ P.support := MvPolynomial.mem_support_iff.2 h0
    have : (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs :=
      Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) ha
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (this.trans hP.2).trans h2

end CharZeroCardCondition_4

open CharZeroCardCondition_4 in
public theorem sizeLeTrans : CharZeroCardCondition_4 := by
  intro ι α β γ K _ _ _ _ _ s ρ n m N w θ u v π hN
  obtain ⟨heightLeFinrank, hF, hΔ, hnum, -, -, -⟩ := π.size
  have hPowEqPowLePowRight_3 : 2 ^ ((m + 1) * (3 * s + 3) ^ 2) ≤ N := le_trans (Nat.le_add_left _ _) hN
  have cardInProof_126 : card γ * card α ≤ N := le_trans (Nat.le_add_right _ _) hN
  have hBlockTriangularEqBy : (m + 1) * (3 * s + 3) ^ 2 < 2 ^ ((m + 1) * (3 * s + 3) ^ 2) := by
    first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _ | exact Nat.nLtPow _
  have hsq : 6 * s + 2 ≤ (3 * s + 3) ^ 2 := by nlinarith
  have hLogLeL : m * (6 * s + 2) ≤ (m + 1) * (3 * s + 3) ^ 2 := Nat.mul_le_mul (Nat.le_succ m) hsq
  have hsL : 5 * s + 1 ≤ (m + 1) * (3 * s + 3) ^ 2 := by nlinarith
  have hA := boundedDegreeMvPolynomial_79 hF.1 hF.2
  have hnA := fun o => boundedDegreeMvPolynomial_79 (hnum o).1 (hnum o).2
  have hMvPolynomialEqBy_2 : (Polynomial.derivative π.F).natDegree ≤ s :=
    (Polynomial.natDegree_derivative_le _).trans (by have := hF.1; omega)
  have hBoundedDegreeEqBy : ∀ i, Bounded (s + s) ((Polynomial.derivative π.F).coeff i) := by
    intro i
    rw [Polynomial.coeff_derivative]
    by_cases hi : i + 1 ≤ s
    · have hC : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1) = C ((i : ℤ) + 1) := by simp
      rw [hC]
      refine boundedDegree_3 (hF.2 (i + 1)) ((boundedDegree_2 (Fin (n + 2)) (Fin (n + 2))         s s 0 0).2.2.2.1 _ ?_)
      have : i + 1 < 2 ^ s := lt_of_le_of_lt hi (by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self s | exact Nat.nLtPow s)
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hF.1; omega), zero_mul]
      exact (boundedDegree_2 (Fin (n + 2)) (Fin (n + 2)) (s + s) (s + s) 0 0).2.1
  have hD := boundedDegree_3 ((boundedDegree_2 (Fin (n + 2)) (Fin (n + 2) ⊕ Unit) s s π.Δ π.Δ).2.2.2.2.2.2.2.2.2.1 hΔ Sum.inl)
    (boundedDegreeMvPolynomial_79 hMvPolynomialEqBy_2 hBoundedDegreeEqBy)
  refine ⟨{mvPolynomialInProof_333 π.F}, fun _ => π.F, by
      show Ideal.span (({mvPolynomialInProof_333 π.F} : Finset (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) :
        Set (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) = Ideal.span {mvPolynomialInProof_333 π.F}
      rw [Finset.coe_singleton],
    (Finset.card_singleton _).le.trans (Nat.one_le_two_pow.trans hPowEqPowLePowRight_3), fun G hG => ?_, fun y => ?_, ?_, ?_, ?_,
    ?_, fun _ => ?_, ?_, fun f => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · have hG' : G = mvPolynomialInProof_333 π.F := Finset.mem_singleton.1 hG
    subst hG'
    exact totalDegreeLeCoeff_4 hA (by omega) hPowEqPowLePowRight_3
  · refine ⟨π.monic.1, by cases y; exact Ideal.subset_span rfl, hF.1.trans (by omega),
      fun k => totalDegreeLeCoeff_4 (hF.2 k) (by omega) hPowEqPowLePowRight_3⟩
  · show Fintype.card (Fin (n + 2)) ≤ N
    rw [Fintype.card_fin]; omega
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show Fintype.card (γ × α) ≤ N
    rw [Fintype.card_prod]; exact cardInProof_126
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show π.wt ≤ N
    omega
  · show 2 * m * π.Δ.totalDegree ≤ N
    have h1 : 2 * m * π.Δ.totalDegree ≤ 2 * m * s := Nat.mul_le_mul_left _ hΔ.1
    have h2 : 2 * m * s ≤ m * (6 * s + 2) := by nlinarith
    omega
  · exact totalDegreeLeCoeff_4 (boundedDegree_4 (boundedDegree_3 (hnA _) (hnA _)) m) (by nlinarith) hPowEqPowLePowRight_3
  · exact totalDegreeLeCoeff_4 hD (by omega) hPowEqPowLePowRight_3
  · exact totalDegreeLeCoeff_4 hA (by omega) hPowEqPowLePowRight_3

end Arithmetic.AbelianHeights.ThetaNullHeight
