import P.AbcPolynomialMethod.TowerConstants.MonicConditionBelowCondition
import P.AbcPolynomialMethod.TowerConstants.TwoPosLeAddRight

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms Arithmetic.E.LamIdentityAbcStatementCondition Arithmetic.TowerConstantsImpl

namespace MonicConditionBelowCondition_2

theorem belowInProof_41 {h y y' c a : ℕ} (ha : BelowInProof h y c a) (hy : y ≤ y') : BelowInProof h y' c a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_right hy c))

theorem gcongrLe (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ cardMaxCandidateOrder s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem maxCandidateOrderBound (s q t : ℕ) : maxCandidateOrder q t ≤ cardMaxCandidateOrder s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem monicConditionLePow_2 (d q l : ℕ) : MonicCondition.sizeDepthFactorial q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + MonicCondition.arithmeticMonicCondition_2 q + 1) / 2) := by positivity
  have h : 4 ^ ((l + MonicCondition.arithmeticMonicCondition_2 q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold MonicCondition.arithmeticMonicCondition_2; omega)
  unfold MonicCondition.sizeDepthFactorial
  omega

theorem belowInProof_23 {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    BelowInProof 0 y 20 (submoduleMaxBeta q s l m) := by
  have n := @belowBelow 0 y hy
  have Y : BelowInProof 0 y 0 y := belowInProof Nat.lt_two_pow_self.le
  have M : BelowInProof 0 y 5 (m + 1) := belowInProof hm
  show BelowInProof 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.lamInProof_2 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.lamInProof_2 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

theorem belowInProof_26 {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
    BelowInProof 0 y 20 (arithmeticInProof_8 d q r) := by
  have n := @belowBelow 0 y hy
  have Y : BelowInProof 0 y 0 y := belowInProof Nat.lt_two_pow_self.le
  have D := Y.lamInProof_2 hd
  have Q := Y.lamInProof_2 hq
  have R := Y.lamInProof_2 hr
  show BelowInProof 0 y 20
    (100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + 100 * (d + 1) ^ 3)
  exact (((((n 100).mul ((Q.add (n 1)).pow 3)).mul (((D.add Q).add (n 2)).pow 2)).add
    (((n 100).mul D).mul ((R.add (n 1)).pow 4))).add ((n 100).mul ((D.add (n 1)).pow 3))).mono (by decide)

end MonicConditionBelowCondition_2

open MonicConditionBelowCondition_2 in
theorem monicConditionGcongrLe_2 : MonicConditionBelowCondition_2 := by
  intro d q t hq _ ha K
  have hl : 24 ≤ monicCondition_2 q t := gcongrLe _ q t hq
  have hr : maxCandidateOrder q t ≤ monicCondition_2 q t := maxCandidateOrderBound _ q t
  have hy : 20 ≤ monicCondition d q t := by unfold monicCondition; omega
  have hd : d ≤ monicCondition d q t := by unfold monicCondition; omega
  have hq' : q ≤ monicCondition d q t := by unfold monicCondition; omega
  have hl' : monicCondition_2 q t ≤ monicCondition d q t := by unfold monicCondition; omega
  have hy' : 20 ≤ 4 * monicCondition d q t + 130 := by omega
  have hb : monicCondition d q t ≤ 4 * monicCondition d q t + 130 := by omega
  have ha' : maxMaxCandidateOrder_2 d q t ^ 4 ≤ 2 ^ (4 * monicCondition d q t + 130) :=
    ha.trans (Nat.pow_le_pow_right two_pos (by omega))
  have O := belowInProof_41 (belowBlockSize (le_add_right hy) K.isTranscendenceBasisInProof).isTranscendenceBasisInProof (by omega :
    monicCondition d q t + (100 + 30) ≤ 4 * monicCondition d q t + 130)
  have J := belowInProof_12 hy' ha' O
  have n := @belowBelow 1 _ hy'
  have Q := (J.add (n 1)).mul O
  have A := belowInProof_41 (belowInProof_23 (s := MonicCondition.arithmeticMonicCondition q) hy hq' hl'
    (monicConditionLePow_2 d q (monicCondition_2 q t))).up hb
  have C := belowInProof_41 (belowInProof_26 hy hd hq' (hr.trans hl')).up hb
  have D : BelowInProof 1 (4 * monicCondition d q t + 130) 0 d :=
    (belowInProof Nat.lt_two_pow_self.le).lamInProof_2 (hd.trans hb)
  have X := ((n 3).mul A).add ((n 8).mul D)
  exact ((((((X.add ((n 2).mul Q)).add (n 1)).mul C).add J).add Q).add (n 1)).mono (by decide)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
