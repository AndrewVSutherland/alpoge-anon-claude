module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition

@[expose] public section

namespace Arithmetic.V.SharpForm

open MvPolynomial

private def subringInProof_482 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) : Subring K where
  carrier := {x | D x = 0}
  mul_mem' {a b} (ha : D a = 0) (hb : D b = 0) := by
    change D (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} (ha : D a = 0) (hb : D b = 0) := by
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := D.map_zero
  neg_mem' {a} (ha : D a = 0) := by
    change D (-a) = 0
    rw [map_neg, ha, neg_zero]

private theorem evalIdentity_335 {K κ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (t : κ → K) (i : κ) (ht : ∀ k, k ≠ i → D (t k) = 0) (P : MvPolynomial κ K)
    (hP : ∀ α, D (P.coeff α) = 0) : D (eval t P) = eval t (pderiv i P) * D (t i) := by
  classical
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (map (subringInProof_482 D).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, hP α⟩, rfl⟩
  clear hP
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, pderiv_C, map_zero, zero_mul, eval_C]
    exact a.2
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | mul_X p n h =>
    rw [map_mul, map_X, eval_mul, eval_X, Derivation.leibniz, h, smul_eq_mul, smul_eq_mul,
      pderiv_mul, eval_add, eval_mul, eval_mul, eval_X]
    by_cases hn : n = i
    · subst hn
      rw [pderiv_X_self, map_one]
      ring
    · rw [pderiv_X_of_ne hn, ht n hn, map_zero]
      ring

private theorem pderivEqZero {K κ : Type} [Field K] (i : κ) (P : MvPolynomial κ K)
    (n : ℕ) (hP : P.totalDegree ≤ n + 1) : (pderiv i P).totalDegree ≤ n := by
  classical
  apply Finset.sup_le
  intro m hm
  have h1 : m + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [coeff_pderiv, h0, zero_mul]
  have h2 := (le_totalDegree h1).trans hP
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h2
  omega

private theorem fEqAlgebraMap {K κ : Type} [Field K] [CharZero K]
    (P : MvPolynomial κ K) (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (Ne.symm hm)
    have hc : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by
      rw [h i]
      rfl
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at hc
    exact (mul_eq_zero.mp hc).resolve_right (Nat.cast_add_one_ne_zero _)

theorem keyMvPolynomial_4 : CharZeroDerivationCondition_10 := by
  intro K κ _ _ t v P hvImpl hc he
  classical
  suffices key : ∀ (n : ℕ) (P : MvPolynomial κ K), P.totalDegree ≤ n →
      (∀ i α, v i (P.coeff α) = 0) → eval t P = 0 → P = 0 from key _ P le_rfl hc he
  intro n
  induction n with
  | zero =>
    intro P hd _ he
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)] at he ⊢
    rw [eval_C] at he
    rw [he, C_0]
  | succ n ih =>
    intro P hd hc he
    have hderImpl : ∀ i, pderiv i P = 0 := fun i => by
      refine ih _ (pderivEqZero i P n hd) (fun j α => ?_) ?_
      · simp [coeff_pderiv, Derivation.leibniz, hc]
      · have h1 := evalIdentity_335 (v i) t i (fun k hk => (hvImpl i k).mpr (Ne.symm hk)) P (hc i)
        rw [he, map_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right (fun h0 => (hvImpl i i).mp h0 rfl)
    rw [fEqAlgebraMap P hderImpl] at he ⊢
    rw [eval_C] at he
    rw [he, C_0]

end Arithmetic.V.SharpForm
