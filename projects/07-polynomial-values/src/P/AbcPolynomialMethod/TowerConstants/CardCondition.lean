import P.AbcPolynomialMethod.TowerConstants.SubgroupElim
import P.AbcPolynomialMethod.TowerConstants.SizeSizes

namespace Arithmetic.ConstantTuple.RuleSystem

@[reducible] def factorialBoundPowLePowRight_2 (a : ℕ) : CardNatAbsCondition where
  sz := SubIffFamCondition_2.towerConstantsSize_2 a
  factorialBound k := by
    have h : (2 * k + 2) ^ 8 ≤ SubIffFamCondition_2.towerConstantsSize_2 a k :=
      Nat.pow_le_pow_right (by omega) (by have : 0 < (a + 1) ^ 4 := by positivity
                                          omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  normLePow d n M := min (WittCoordinateVanishing.arithmeticExplicitInequalities d n M) (arithmeticConstantTuple_2 d n M)
  powBoundInProof_92 _ _ _ := min_le_right _ _

def CardCondition_15 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @toAffinePoint_2 (factorialBoundPowLePowRight_2 a) ι κ φ _ _ _ n s k

end Arithmetic.ConstantTuple.RuleSystem
