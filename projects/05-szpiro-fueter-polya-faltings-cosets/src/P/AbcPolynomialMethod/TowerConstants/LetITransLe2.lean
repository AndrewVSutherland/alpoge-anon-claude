import P.AbcPolynomialMethod.NullSpaceVanishing.LeTransLtOfLtOfLe2
import P.AbcPolynomialMethod.TowerConstants.CardCondition4
import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition2

namespace Arithmetic.ConstantTuple.SizedImpl

theorem letITransLe (h : CardCondition_15) : TowerConstantsImpl.AbcStatementRelativeInequalityAt := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := towerConstantsFactorialBound a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine leTransLtOfLtOfLe_2 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (subgroupInProof ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end Arithmetic.ConstantTuple.SizedImpl
