import P.BombieriLangHeights.HeightTransferSites.MvPolynomialDataCondition3
import P.BombieriLangHeights.HeightTransferSites.AckGt

namespace Arithmetic.LogarithmicHeights

open V.EffectiveForm HeightTransfer TwoTopTheory

theorem mvPolynomialIffEval (mono : ProjectiveHeights.MvPolynomialAlgebraicIndependent) {m : ℕ} (hm : 16 ≤ m) (levels : CoeffCondition fun n => n * 2 ^ 2 ^ (n + 12))
    {P : (ℕ → ℕ) → Prop} (step : ∀ G G', Lift G G' → FamGenCondition G → P G') :
    (MvPolynomialDataCondition_6 fun g => ack (m + 3) (g + 5)) ∧ (FamGenCondition fun g => ack (m + 5) (g + 5)) ∧
      P fun g => ack (m + 5) (g + 5) := by
  have k := ProjectiveHeights.jumpAck_5 hm
  have k' := ProjectiveHeights.jumpAck_5 (hm.trans m.le_succ)
  have hK' : ValuationCondition (ack (m + 1))^[5] := valuationConditionAck (by omega)
  have up : ∀ b, jump (ack m)^[5] b ≤ (ack (m + 1))^[5] b := jumpLeAck_2 (by omega) fun _ => le_rfl
  have top : ∀ b, jump (jump (jump (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (jumpLeAck_2 (by omega) (jumpLeAck_2 (by omega) (jumpLeAck_2 (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (ProjectiveHeights.monomialLeCard _ b)
  have two := ProjectiveHeights.jumpLeAck_8 (m := m) (by omega)
  have le := ProjectiveHeights.jumpAck_4 mono hm
  have mid := hK'.powLeJump (i := 2) (by norm_num)
  generalize jump (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have singleMembership := hG.liftInProof_3 1 fun _ h => countableEqEval levels (fun n hn => Nat.mul_pos hn (Nat.two_pow_pos _))
    (fun n => hG.up (hG.mulLeMax (hG.bLePow 5 n) (hG.powLeExp (hG.powLeExp (hG.add_memInProof (hG.bLePow 2 n)
      (le_trans (by norm_num) (hG.powBoundInProof_7 n)))))) (by norm_num)) h (le.at hG 1)
  have hH := k'.good.jumpImpl
  have evalIdentity_4 := hH.liftInProof_3 0 fun _ h => canonicalHeightsOneNeZero k'.good k'.good.xLeJump h k'.bGt k'.algebraicIndependentGtIdeal
    (singleMembership _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b))
  exact ⟨singleMembership.next hG (by norm_num) _ two, evalIdentity_4.next hH (by norm_num) _ top,
    (hH.liftInProof_3 1 fun _ h => step _ _ h (evalIdentity_4.at hH 1)).next hH (by norm_num) _ top⟩

end Arithmetic.LogarithmicHeights
