module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory

open AbcStatement MvPolynomial

variable {p : ℕ}

private lemma zModEqZero_23 (Λ : PeriodPair) : elimCexp Λ (0 : Fin 2 → ZMod 2) = 0 := by
  simp [elimCexp]

private lemma aevalIdentity_825 (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p)
    (P : MvPolynomial (Fin 3) ℤ) :
    aeval (weierstrassPDerivWeierstrassP Λ) (rename (corollariesInProof_99 h a) P) =
      aeval ![Λ.weierstrassP (elimCexp_2 Λ h a), Λ.derivWeierstrassP (elimCexp_2 Λ h a),
        Λ.g₂ / 2] P := by
  have hvImpl : weierstrassPDerivWeierstrassP Λ ∘ corollariesInProof_99 h a = ![Λ.weierstrassP (elimCexp_2 Λ h a),
      Λ.derivWeierstrassP (elimCexp_2 Λ h a), Λ.g₂ / 2] := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_rename, hvImpl]

private lemma aevalEqSum_11 [NeZero p] (Λ : PeriodPair) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aeval (weierstrassPDerivWeierstrassP Λ) (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none) :
        MvPolynomial (arithmeticAbelianHeights_24 p) ℤ) =
      ∑ i, (b i : ℂ) * weierstrassPElimCexp Λ (S i m) := by
  simp [weierstrassPElimCexp, weierstrassPDerivWeierstrassP, elimCexp_2, zModEqZero_23]

theorem mvPolynomialMapSum : CorollariesCondition_149 := by
  intro hLevelIdentity cardCondition_61 p _ Λ Q N S b a k hp hQ
  rw [cardCondition_61 p Λ _ _ k hp, mvPolynomialInProof_204, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aevalEqSum_11, map_sum]
  congr 1
  · simp [Finset.sum_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, aevalIdentity_825, aevalIdentity_825,
      ← hQ _ _ (hLevelIdentity p Λ (m 0) hp).1, ← hQ _ _ (hLevelIdentity p Λ (m 1) hp).2]
    simp [mul_assoc]

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory
