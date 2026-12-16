module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem mvPolynomialEqCoeff_50 (d e : ℕ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
    (n : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) :
    (mvPolynomialInProof_166 d e P).coeff n =
      if inlInProof_30 n = d ∧ inrInProof_12 n = e then P.coeff n else 0 := by
  classical
  unfold mvPolynomialInProof_166
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : P.coeff n = 0
  · simp [h]
  · simp [Finset.mem_filter, mem_support_iff, h]

private theorem mvPolynomialIdentity_578 (d e : ℕ)
    (P Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    mvPolynomialInProof_166 d e (P + Q) = mvPolynomialInProof_166 d e P + mvPolynomialInProof_166 d e Q := by
  ext n
  by_cases hc : inlInProof_30 n = d ∧ inrInProof_12 n = e <;>
    simp [mvPolynomialEqCoeff_50, hc]

private theorem mvPolynomialEqMonomial_17 (d e : ℕ)
    (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (a : ℂ) :
    mvPolynomialInProof_166 d e (monomial m a) =
      if inlInProof_30 m = d ∧ inrInProof_12 m = e then monomial m a else 0 := by
  ext n
  rw [mvPolynomialEqCoeff_50, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    by_cases hc : inlInProof_30 m = d ∧ inrInProof_12 m = e <;> simp [hc]
  · by_cases hc : inlInProof_30 m = d ∧ inrInProof_12 m = e <;> simp [hc, coeff_monomial, hmn]

private theorem mvPolynomialEqMonomial_12 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (a : ℂ) :
    mvPolynomialInProof_207 σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * m.prod fun x k => Sum.elim ε ε x ^ k) := by
  have key : ∀ x : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M,
      Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
        (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
          MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) := by
    rintro (c | c) <;> rfl
  rw [mvPolynomialInProof_207, aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [key, mul_pow, Finsupp.prod_mul, algebraMap_eq, C_mul, map_finsuppProd, map_pow]
  ring

private theorem mapDomainIdentity_13 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) :
    inlInProof_30 (m.mapDomain (Sum.map σ σ)) = inlInProof_30 m := by
  unfold inlInProof_30
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inl c)

private theorem mapDomainIdentity_7 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) :
    inrInProof_12 (m.mapDomain (Sum.map σ σ)) = inrInProof_12 m := by
  unfold inrInProof_12
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inr c)

theorem mvPolynomialInductionOn_3 (g M : ℕ) : MvPolynomialMvPolynomialCondition_8 g M := by
  intro φ σ ε P d e
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [map_monomial, mvPolynomialEqMonomial_12, mvPolynomialEqMonomial_17, mvPolynomialEqMonomial_17,
      mapDomainIdentity_13, mapDomainIdentity_7]
    split_ifs
    · rw [map_monomial, mvPolynomialEqMonomial_12]
    · simp
  | add p q hp hq =>
    simp only [map_add, mvPolynomialIdentity_578, hp, hq]

end Arithmetic.AbelianHeights
