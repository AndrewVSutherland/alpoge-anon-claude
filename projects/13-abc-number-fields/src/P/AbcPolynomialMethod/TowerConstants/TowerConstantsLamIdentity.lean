import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.AbcStatements.Tower
import P.AbcPolynomialMethod.TowerConstants.SizeMax
import P.ResidueGeometry.UnipotentAveraging.ETHl
import P.ResidueGeometry.PrimeErrorTerms.PrimesErr
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition
import P.AbcPolynomialMethod.TowerConstants.ConstantH

namespace Arithmetic.SubIffFamCondition_2
open E modularFormCard E.LamIdentityAbcStatementCondition WittCoordinateVanishing
open TowerConstantsImpl (belowInProof_3)

theorem belowInProof_4 {y c y' a : ℕ} (h : BelowInProof 0 y c a) (le : y + c ≤ y') : BelowInProof 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem belowInProof_7 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : BelowInProof 0 y 0 a :=
  belowInProof (h.trans (Nat.pow_le_pow_right two_pos le))

theorem belowConstantFamily {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : BelowInProof 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : BelowInProof 0 y 0 K) :
        BelowInProof 0 (y + 3 * i + 100) 0 (ConstantFamily.comparisonConstant (a ^ 2) a K) := by
  have n := @belowBelow 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : BelowInProof 0 y 0 (a ^ 2) := belowInProof_7 ha hi
  have A : BelowInProof 0 y 0 a := b.lamInProof_2 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := belowInProof_3
    (((belowInProof_3 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (belowInProof_3 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, BelowInProof 0 y c z → c ≤ 30 → BelowInProof 0 (y + 2 * i + 30) 0 z :=
      fun h hc => belowInProof_4 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (belowInProof_4 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := belowInProof_3 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact belowInProof_4 ((((belowInProof_4 X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (belowInProof_4 Z (by omega))).add
    (belowInProof_4 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end Arithmetic.SubIffFamCondition_2
