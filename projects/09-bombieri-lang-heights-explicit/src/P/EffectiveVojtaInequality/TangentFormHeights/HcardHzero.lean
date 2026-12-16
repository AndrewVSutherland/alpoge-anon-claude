import P.EffectiveVojtaInequality.TangentFormHeights.DualConditionOrderOneCenters

namespace Arithmetic.TangentFormHeights.PrimeCharPCondition
open MvPolynomial

namespace ArithmeticCondition_573

theorem mvPolynomialIdentity_488 (e : ℕ → ℕ) (U j : ℕ) : mvPolynomialInProof_105 e U (j + 1) = matrixEqFinitePlace e (mvPolynomialInProof_105 e U j) :=
  Function.iterate_succ_apply' _ _ _

theorem mvPolynomialBound_27 (e : ℕ → ℕ) (U j : ℕ) : mvPolynomialInProof_105 e U j ≤ mvPolynomialInProof_105 e U (j + 1) := by
  rw [mvPolynomialIdentity_488]
  exact Nat.le_add_right _ _

theorem uLeMvPolynomial_2 (e : ℕ → ℕ) (U : ℕ) : ∀ j, U ≤ mvPolynomialInProof_105 e U j
  | 0 => le_rfl
  | j + 1 => (uLeMvPolynomial_2 e U j).trans (mvPolynomialBound_27 e U j)

theorem sizeInProof_2 {ι B : Type} [DecidableEq B] {β : ι → B} {n n' : ℕ} {G : MvPolynomial ι ℤ} (h : n ≤ n')
    (hG : IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition β n G) : IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition β n' G :=
  ⟨hG.1, hG.2.1.trans h, fun α => (hG.2.2 α).trans h⟩

end ArithmeticCondition_573

open ArithmeticCondition_573 in
theorem hcardHzero : ArithmeticCondition_573 := by
  intro hAdd sumElimInProof_5 τ F _ _ _ _ β x e U j S v ι ρ hvImpl hcard hmax finsuppSingle_53 hzeroImpl
  refine ⟨fun s hs hβ i => ?_, ?_⟩
  · by_contra hNeInProof
    obtain ⟨S', hS'⟩ := hAdd τ F β x _ _ S v (ρ i) s hvImpl (mvPolynomialBound_27 e U j)
      (sizeInProof_2 (uLeMvPolynomial_2 e U (j + 1)) (finsuppSingle_53 i)) (hzeroImpl i) hs hNeInProof (fun h => by simp [hβ] at h)
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])
  · rintro ⟨H, hH, hHs, hHEqSpan, hAevalIdentity_5⟩
    obtain ⟨s, hs, S', hS'⟩ := sumElimInProof_5 τ F β x _ _ S v H hvImpl hH hHs hHEqSpan hAevalIdentity_5
    rw [mvPolynomialIdentity_488] at hmax
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])

end Arithmetic.TangentFormHeights.PrimeCharPCondition
