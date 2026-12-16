import P.AbcPolynomialMethod.TowerConstants.SizeMax
import P.AbcPolynomialMethod.TowerConstants.Below

namespace Arithmetic.TowerConstantsImpl
open E modularFormCard E.LamIdentityAbcStatementCondition

def LamIdentityMonicConditionCondition : Prop := ∀ d t : ℕ, 1 ≤ cNePolynomial d t ∧ cNePolynomial d t ≤ 2 ^ (modularFormCard.lamIdentity E.MonicCondition.submoduleInProof_50 d t + 8) ∧ 1 ≤ size d t ∧ size d t ≤ 2 ^ 2 ^ (8 * cNePolynomial d t)

theorem belowInProof_3 {y c a b j : ℕ} (ha : BelowInProof 0 y c a) (hb : b ≤ 2 ^ j) : BelowInProof 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

theorem lLeMonicCondition (l : ℕ) : l ≤ MonicCondition.inlInProof_6 l + 1 ∧ MonicCondition.inlInProof_6 l + 1 ≤ 2 ^ (l + 7) := by
  have e : MonicCondition.inlInProof_6 l + 1 = 2 ^ (2 * ((l + 6 + 1) / 2)) := by
    rw [MonicCondition.inlInProof_6, MonicCondition.mBImpl, MonicCondition.boundedDegreeMvPolynomial_6, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
      show 4 = 2 ^ 2 from rfl]
  rw [e]
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.pow_le_pow_right two_pos (by omega)⟩

theorem towerBoundInProof_18 {d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) : (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8) := by
  have h₁ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  calc (17 + 3 * r ^ 2) * d ≤ 2 ^ 5 * r ^ 2 * r := Nat.mul_le_mul (by omega) hd
    _ = 2 ^ 5 * r ^ 3 := by ring
    _ ≤ 2 ^ 5 * (2 ^ r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = 2 ^ (5 + r * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (100 * r + 8) := Nat.pow_le_pow_right two_pos (by omega)

theorem belowMonicCondition {d r l S : ℕ} (hl : 20 ≤ l) (hr : r ≤ l) (hd : d ≤ l) (hS : MonicCondition.inlInProof_6 l + 1 = S) :
    BelowInProof 0 (S + 2 * S) 40 (powEqMul d r MonicCondition.submoduleInProof_50 l (MonicCondition.inlInProof_6 l) (MonicCondition.inlInProof_18 l)) := by
  have hLogBound_44 : l ≤ S := hS ▸ (lLeMonicCondition l).1
  have small : ∀ {y a : ℕ}, a ≤ y → BelowInProof 0 y 0 a := fun h => belowInProof (h.trans Nat.lt_two_pow_self.le)
  have n₀ := @belowBelow 0 S (by omega)
  have n := @belowBelow 0 (S + 2 * S) (by omega)
  have N := ((n₀ 2).mul (((n₀ 8).mul ((small hS.le).pow 2)).mul
    ((small hLogBound_44).add (n₀ (MonicCondition.isAdicCompleteIdeal_2 + 2) (by decide))))).add (n₀ 1)
  have κ : BelowInProof 0 (S + 2 * S) 20 (MonicCondition.inlInProof_18 l + 1) :=
    ((belowInProof_3 N (Nat.pow_le_pow_right two_pos (show 2 * MonicCondition.inlInProof_6 l ≤ 2 * S by omega))).lamInProof_2
      (monicConditionLePow _ _)).mono (by decide)
  have P : BelowInProof 0 (S + 2 * S) 2 ((8 * d) ^ (d + 1)) :=
    belowInProof_3 ((n₀ 8).mul (small (hd.trans hLogBound_44)))
      ((show d + 1 ≤ 2 * S by omega).trans Nat.lt_two_pow_self.le)
  have D : BelowInProof 0 (S + 2 * S) 0 d := small (by omega)
  have R : BelowInProof 0 (S + 2 * S) 0 r := small (by omega)
  have L : BelowInProof 0 (S + 2 * S) 0 l := small (by omega)
  have M : BelowInProof 0 (S + 2 * S) 0 (MonicCondition.inlInProof_6 l + 1) := small (by omega)
  exact ((((n 100).mul D).mul (R.pow 4)).mul ((((n 8).mul (M.pow 2)).mul ((L.add (n MonicCondition.submoduleInProof_50 (by decide))).add (n 1))).add
    (P.mul κ))).mono (by decide)

theorem blockSizePos (k : ℕ) : 0 < blockSize k :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.mul_pos (by norm_num) (Nat.pow_pos k.succ_pos)))

theorem lamIdentityMonicCondition : LamIdentityMonicConditionCondition := by
  intro d t
  have e : lamIdentity MonicCondition.submoduleInProof_50 d t = 100 * lamIdentityMatrix d t := by rw [lamIdentity, lamIdentityMatrix, MonicCondition.submoduleIdentity_49]; ring
  have h1 := unfoldLe d t
  have h2 := mulBoundInProof_88 d t
  rw [cNePolynomial, size, lamIdentityBlockSize]
  generalize lamIdentity MonicCondition.submoduleInProof_50 d t = l at e ⊢
  generalize lamIdentityMatrix d t = r at e h1 h2 ⊢
  obtain ⟨m₁, m₂⟩ := lLeMonicCondition l
  have K := belowMonicCondition (d := d) (r := r) (l := l) (by omega) (by omega) (by omega) rfl
  have O : _ ≤ 2 ^ 2 ^ (_ + _) := (belowBlockSize (by omega) K.isTranscendenceBasisInProof).mono (c' := 100) (by decide)
  exact ⟨le_max_of_le_right (by omega), max_le (e ▸ towerBoundInProof_18 (by omega) (by omega))
    (m₂.trans (Nat.pow_le_pow_right two_pos (by omega))), blockSizePos _,
    O.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))⟩

end Arithmetic.TowerConstantsImpl
