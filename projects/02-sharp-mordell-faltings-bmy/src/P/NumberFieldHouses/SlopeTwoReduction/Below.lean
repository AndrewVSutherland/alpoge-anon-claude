import P.NumberFieldHouses.RestrictionOfScalars.ArithmeticFlatCondition
import P.AbcPolynomialMethod.TowerConstants.TowerConstantsLamIdentity
import P.AbcPolynomialMethod.TowerConstants.SizeHeight

namespace Arithmetic.Flat
open E E.LamIdentityAbcStatementCondition Arithmetic.AllDegreesForm.KeepKeepData
open SubIffFamCondition_2 (belowInProof_4)
open TowerConstantsImpl (belowInProof_3)

theorem powBoundInProof_146 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : maxConstantFamily n ≤ 2 ^ (3 * x + 56) :=
  calc maxConstantFamily n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((AbcPolynomialMethod.maxLePow_2 h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem belowInProof_15 {x n b k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (a₁ : b ≤ 2 ^ (2 * x + 6))
    (hk : BelowInProof 0 (2 * x + 100) 16 k) : BelowInProof 0 (36 * x + 430) 0 (arithmeticFlat_3 n b k) := by
  have c := @belowBelow 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  unfold arithmeticFlat_3 towerConstantsMax constantFamilyComparisonConstant_3 constantFamilyComparisonConstant
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have T : BelowInProof 0 (9 * x + 145) 0 (RationalAbc.towerConstantsSize_2 b b n k) :=
    belowInProof_4 (belowInProof_3 ((((c 2).mul hk).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize RationalAbc.towerConstantsSize_2 b b n k = R at T
  have c₁ := @belowBelow 0 (9 * x + 145) (by omega)
  have h2 : BelowInProof 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := SubIffFamCondition_2.belowConstantFamily (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (belowInProof_4 (belowInProof_3 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).isTranscendenceBasisInProof
  have m := ((belowInProof_4 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((belowInProof_4 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := belowInProof_4 (belowInProof_3 Q (powBoundInProof_146 h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @belowBelow 0 (36 * x + 420) (by omega) 1
  exact belowInProof_4 (((M.add u).mul (belowInProof_4 T (by omega))).mono (c' := 10) (by decide)) (by omega)

end Arithmetic.Flat
