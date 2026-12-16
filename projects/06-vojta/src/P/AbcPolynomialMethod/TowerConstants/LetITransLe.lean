import P.AbcPolynomialMethod.NullSpaceVanishing.LeTransLtOfLtOfLe
import P.AbcPolynomialMethod.TowerConstants.CardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity

namespace Arithmetic.ConstantTuple.RuleSystem

theorem primeMin_2 (a : ℕ) (h : WittCoordinateVanishing.PrimeIsAlgClosedCondition WittCoordinateVanishing.arithmeticExplicitInequalities) : @C2Impl (factorialBoundPowLePowRight_2 a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (WittCoordinateVanishing.arithmeticExplicitInequalities d n M) (arithmeticConstantTuple_2 d n M) with hle | hle
  · simpa only [CardNatAbsCondition.normLePow, min_eq_left hle] using h d n M
  · simpa only [CardNatAbsCondition.normLePow, min_eq_right hle] using coeffIdentity_3 d n M

theorem letITransLe (h : CardCondition_15) : SubIffFamCondition_2.AbcStatementRelativeInequalityAt := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := factorialBoundPowLePowRight_2 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine leTransLtOfLtOfLe_2 (primeMin_2 a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (subgroupInProof ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end Arithmetic.ConstantTuple.RuleSystem
