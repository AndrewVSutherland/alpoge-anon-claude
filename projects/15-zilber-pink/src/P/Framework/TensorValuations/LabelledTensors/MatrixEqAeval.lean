module

public import P.Framework.TensorValuations.LabelledTensors.OfIsomorphic
public import P.Framework.TensorValuations.LabelledTensors.NcardCard

@[expose] public section

open Finset Polynomial

namespace ArithmeticProofFramework.ProdIteEqNatDegreeProdLeTheory

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

noncomputable def prodIteMemEq {M N : Type} [DecidableEq N] [Zero N] (W : Finset V)
    (t : ∀ v, X v × M → N → ℚ[X]) (v : V)
    (a : X v × M) (b : X v × N) : ℚ[X] :=
  if v ∈ W then if b.1 = a.1 then t v a b.2 else 0 else if b = (a.1, 0) then 1 else 0

theorem sumMulSumOfInjective {M N : Type} [Fintype N] [DecidableEq N] [Zero N] {W : Finset V} {q : V}
    (hq : q ∈ W) (t : ∀ v, X v × M → N → ℚ[X]) (T : (∀ v, X v) → ℚ) (x : ∀ v, X v × M) :
    ∑ z : ∀ v, X v × N, (∏ v, prodIteMemEq W t v (x v) (z v)) * C (tensorKroneckerProduct T (equalityTensor (A := N) W) z) =
      (∑ ρ : N, ∏ v ∈ W, t v (x v) ρ) * C (T fun v => (x v).1) := by
  rw [sum_mul]
  refine (Fintype.sum_of_injective (fun ρ v => ((x v).1, if v ∈ W then ρ else 0))
    (fun ρ ρ' h => by simpa [hq] using congrFun h q) _ _ (fun z hz => ?_)
    fun ρ => by simp +contextual [prodIteMemEq, tensorKroneckerProduct, equalityTensor, Fintype.prod_ite_mem]).symm
  by_contra hNeInProof
  have h1 : ∀ v, prodIteMemEq W t v (x v) (z v) ≠ 0 := fun v hvImpl =>
    hNeInProof (by rw [prod_eq_zero (mem_univ v) hvImpl, zero_mul])
  have hu : ∀ u ∈ W, ∀ v ∈ W, (z u).2 = (z v).2 := by
    by_contra h
    exact hNeInProof (by simp [tensorKroneckerProduct, equalityTensor, h])
  refine hz ⟨(z q).2, funext fun v => ?_⟩
  have h1 := h1 v
  by_cases hvImpl : v ∈ W
  · have h3 : (z v).1 = (x v).1 := by
      by_contra h
      exact h1 (by simp [prodIteMemEq, hvImpl, h])
    ext <;> simp [hvImpl, h3, hu v hvImpl q hq]
  · have h3 : z v = ((x v).1, 0) := by
      by_contra h
      exact h1 (by simp [prodIteMemEq, hvImpl, h])
    simp [hvImpl, h3]

noncomputable def matrixEqAeval {M : ℕ} (N D : ℕ) (q s₀ : V) (c : ∀ v, X v → Fin M) (v : V)
    (a : X v × Fin M) (ρ : Fin N) :
    ℚ[X] :=
  if v = q then C ((zeroLocusNeEval ρ).coeff (a.2 + D)) * Polynomial.X ^ (M - a.2) ^ 2
  else (if v = s₀ then C (existsIdealMvPolynomial ρ ^ (c v a.1 : ℕ)) *
      Polynomial.X ^ (c v a.1 * (M + 2 * D + (M - c v a.1))) else 1) *
    (ncardCard D s₀ v a.2).comp (C (existsIdealMvPolynomial ρ) * Polynomial.X ^ (2 * (M - c v a.1)))

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem insertEqCoeff {M : ℕ} (N D : ℕ) {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S)
    (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) {τ : Fin M} (hτ : ∀ s ∈ S, c s (x s).1 = τ) (ρ : Fin N) :
    ∏ v ∈ insert q S, matrixEqAeval N D q s₀ c v (x v) ρ =
      C ((zeroLocusNeEval ρ).coeff ((x q).2 + D)) * Polynomial.X ^ (M - (x q).2) ^ 2 *
        (C (existsIdealMvPolynomial ρ ^ (τ : ℕ)) * Polynomial.X ^ (τ * (M + 2 * D + (M - τ))) *
          (∏ s ∈ S, ncardCard D s₀ s (x s).2).comp (C (existsIdealMvPolynomial ρ) * Polynomial.X ^ (2 * (M - τ)))) := by
  rw [prod_insert hq, matrixEqAeval, if_pos rfl, prod_congr rfl fun s hs' => by
    rw [matrixEqAeval, if_neg (ne_of_mem_of_not_mem hs' hq), hτ s hs'], prod_mul_distrib, prod_ite_eq',
    if_pos hs, Polynomial.prod_comp]

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem cardEqPow_3 {M : ℕ} {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S)
    (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) (hc : ∀ u ∈ S, ∀ v ∈ S, c u (x u).1 = c v (x v).1) {D : ℕ}
    (hD : D = (S.erase s₀).card * M) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin (2 * S.card * M + 1), ∏ v ∈ insert q S,
        matrixEqAeval (2 * S.card * M + 1) D q s₀ c v (x v) ρ).coeff i =
      if i = 2 * M * D + M ^ 2 then
        if (∀ u ∈ S, c u (x u).1 = (x q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 then 1 else 0
      else 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ s ∈ S, c s (x s).1 = τ := ⟨_, fun s h => hc s h s₀ hs⟩
  have h1 : (∏ s ∈ S, ncardCard D s₀ s (x s).2).natDegree ≤ 2 * D := by
    subst hD
    exact ncardCardLeErase hs _
  have hk := card_erase_add_one hs
  have hQ : (τ : ℕ) + (∏ s ∈ S, ncardCard D s₀ s (x s).2).natDegree < 2 * S.card * M + 1 := by
    rw [← hk]
    nlinarith [τ.is_lt]
  rw [sum_congr rfl fun ρ _ => insertEqCoeff _ D hq hs c x hτ ρ,
    coeffIdentity_76 τ.is_lt.le (x q).2.is_lt.le _ hQ hi, ite_and, hD, ncardCardIdentity hs]
  refine if_congr Iff.rfl (if_congr ⟨fun h u hu => (hτ u hu).trans (Fin.ext h),
    fun h => congrArg Fin.val ((hτ s₀ hs).symm.trans (h s₀ hs))⟩ (by congr) rfl) rfl

end ArithmeticProofFramework.ProdIteEqNatDegreeProdLeTheory
