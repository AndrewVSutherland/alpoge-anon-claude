module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticCondition

@[expose] public section

namespace Arithmetic.V.GrowthSteps
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.WittVectorMethod.BlowupSubstitution
open Fintype (card)

theorem hcountEquivFin : ArithmeticCondition_102 := by
  intro hU htwImpl hNeInProof hvan idealSpan_48 hch hcountImpl hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (mvPolynomialWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold mvPolynomialWittVector_7
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, fderivInProof_23, hNatEmbedding⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (mvPolynomialWittVector_7 e ρ) hf
  obtain ⟨q, hq0Impl, hc, ht, hw, hbasisInProof_3, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 hcountImpl η fderivInProof_23 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨supportRename p K e (2 ^ l) (l + 10 * g + 10) q, hNeInProof p K _ _ e _ _ q ht' hq0Impl,
    htwImpl p K _ _ e _ _ q hc ht', hvan p K σ ν ρ l y _ _ e η hNatEmbedding q ht' hw hk, ?_⟩
  exact idealSpan_48 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw hbasisInProof_3

end Arithmetic.V.GrowthSteps
