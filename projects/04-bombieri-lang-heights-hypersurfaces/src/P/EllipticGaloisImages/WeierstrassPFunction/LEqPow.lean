module
public import P.EllipticGaloisImages.WeierstrassPFunction.DerivWeierstrassP

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem lEqPow {k : Type*} [Field k] {F₁ E₁ F₂ E₂ : k[X]} {n₁ n₂ e : ℕ}
    (hF₁ : F₁.Monic) (hNatDegreeEqAdd_3 : F₁.natDegree = 2 * n₁ + 1) (hCoeffMemExpBound : E₁.Monic)
    (hNatDegreeEqMul_3 : E₁.natDegree = 2 * n₁) (hF₂ : F₂.Monic) (hNatDegreeEqAdd_2 : F₂.natDegree = 2 * n₂ + 1)
    (monicInProof_35 : E₂.Monic) (hNatDegreeEqMul_5 : E₂.natDegree = 2 * n₂) {l m : k} (S : Finset k)
    (hS : e * (2 * n₁ + 2 * n₂ + 1) < S.card)
    (hvalImpl : ∀ x ∈ S, l * F₁.eval x ^ e * E₂.eval x ^ e = m * F₂.eval x ^ e * E₁.eval x ^ e) :
    l = m ∧ C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
  have hP : (F₁ ^ e * E₂ ^ e).Monic := (hF₁.pow e).mul (monicInProof_35.pow e)
  have hQ : (F₂ ^ e * E₁ ^ e).Monic := (hF₂.pow e).mul (hCoeffMemExpBound.pow e)
  have hNatDegreeLeN : (F₁ ^ e * E₂ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₁.pow e).natDegree_mul (monicInProof_35.pow e), natDegree_pow, natDegree_pow, hNatDegreeEqAdd_3, hNatDegreeEqMul_5]
    ring
  have hNatDegreeLeN_2 : (F₂ ^ e * E₁ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₂.pow e).natDegree_mul (hCoeffMemExpBound.pow e), natDegree_pow, natDegree_pow, hNatDegreeEqAdd_2, hNatDegreeEqMul_3]
    ring
  have hidImpl : C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S (fun x hx => ?_) ?_
    · simpa only [eval_mul, eval_pow, eval_C] using hvalImpl x hx
    · rw [mul_assoc, mul_assoc]
      exact max_lt ((natDegree_C_mul_le _ _).trans_lt (hNatDegreeLeN ▸ hS))
        ((natDegree_C_mul_le _ _).trans_lt (hNatDegreeLeN_2 ▸ hS))
  refine ⟨?_, hidImpl⟩
  have hc : (C l * (F₁ ^ e * E₂ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) =
      (C m * (F₂ ^ e * E₁ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) := by
    rw [← mul_assoc, ← mul_assoc, hidImpl]
  rw [coeff_C_mul, coeff_C_mul, ← hNatDegreeLeN, hP.coeff_natDegree, hNatDegreeLeN, ← hNatDegreeLeN_2, hQ.coeff_natDegree,
    mul_one, mul_one] at hc
  exact hc

end Corollaries.LargeModPImage
