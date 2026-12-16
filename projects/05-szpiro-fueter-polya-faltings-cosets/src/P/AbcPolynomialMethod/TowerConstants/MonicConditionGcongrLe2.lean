import P.AbcPolynomialMethod.TowerConstants.DegreeBelow

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms Arithmetic.E.LamIdentityAbcStatementCondition

private theorem gcongrLe (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ cardMaxCandidateOrder s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

private theorem maxCandidateOrderBound (s q t : ℕ) : maxCandidateOrder q t ≤ cardMaxCandidateOrder s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

private theorem monicConditionLePow_2 (d q l : ℕ) : MonicCondition.sizeDepthFactorial q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + MonicCondition.arithmeticMonicCondition_2 q + 1) / 2) := by positivity
  have h : 4 ^ ((l + MonicCondition.arithmeticMonicCondition_2 q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold MonicCondition.arithmeticMonicCondition_2; omega)
  unfold MonicCondition.sizeDepthFactorial
  omega

private theorem belowInProof_23 {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    BelowInProof 0 y 20 (submoduleMaxBeta q s l m) := by
  have n := @belowBelow 0 y hy
  have Y : BelowInProof 0 y 0 y := belowInProof Nat.lt_two_pow_self.le
  have M : BelowInProof 0 y 5 (m + 1) := belowInProof hm
  show BelowInProof 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.lamInProof_2 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.lamInProof_2 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

private theorem belowInProof_26 {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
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

theorem monicConditionGcongrLe : BelowMonicConditionCondition := by
  intro d q t hq K
  have hl : 24 ≤ monicCondition_2 q t := gcongrLe _ q t hq
  have hr : maxCandidateOrder q t ≤ monicCondition_2 q t := maxCandidateOrderBound _ q t
  have hy : 20 ≤ monicCondition d q t := by unfold monicCondition; omega
  have hd : d ≤ monicCondition d q t := by unfold monicCondition; omega
  have hq' : q ≤ monicCondition d q t := by unfold monicCondition; omega
  have hl' : monicCondition_2 q t ≤ monicCondition d q t := by unfold monicCondition; omega
  have O := (belowBlockSize (le_add_right hy) K.isTranscendenceBasisInProof).belowInProof_5
  have B := (belowConstantZero (le_add_right hy) O.isTranscendenceBasisInProof).belowInProof_5
  have A := belowInProof_23 (s := MonicCondition.arithmeticMonicCondition q) hy hq' hl' (monicConditionLePow_2 d q (monicCondition_2 q t))
  have C := belowInProof_26 hy hd hq' (hr.trans hl')
  have n := @belowBelow 0 _ hy
  have one : BelowInProof 7 (monicCondition d q t) 0 1 := belowBelow hy 1
  have two : BelowInProof 7 (monicCondition d q t) 0 2 := belowBelow hy 2
  have D : BelowInProof 0 (monicCondition d q t) 0 d := (belowInProof Nat.lt_two_pow_self.le).lamInProof_2 hd
  have X := ((n 3).mul A).add ((n 8).mul D)
  have P := (B.add one).mul O.up.up.up.up.up.up
  exact (((((X.up.up.up.up.up.up.up.add (two.mul P)).add one).mul
    C.up.up.up.up.up.up.up).add B).add P).add one |>.mono (by decide)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
