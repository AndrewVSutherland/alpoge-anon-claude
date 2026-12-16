import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition

namespace ExplicitBounds.CurveHeights
open Arithmetic
open AbcPolynomialMethod

structure BelowInProof (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace BelowInProof
variable {X e e' a b : ℕ}

theorem mono (hX : 2 ≤ X) (h : BelowInProof X e a) (he : e ≤ e') : BelowInProof X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩
theorem lamInProof_2 (h : BelowInProof X e a) (hb : b ≤ a) : BelowInProof X e b := ⟨hb.trans h.le⟩
theorem mul (h : BelowInProof X e a) (h' : BelowInProof X e' b) : BelowInProof X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩
theorem pow (h : BelowInProof X e a) (b : ℕ) : BelowInProof X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩
theorem add (hX : 2 ≤ X) (h : BelowInProof X e a) (h' : BelowInProof X e b) : BelowInProof X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩
theorem succImpl (hX : 2 ≤ X) (h : BelowInProof X e a) : BelowInProof X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : BelowInProof X e a :=
  ⟨h.trans (Nat.pow_le_pow_left hX e)⟩
end BelowInProof

variable {X d : ℕ}

theorem belowSqrtLog (hd : 1 ≤ d) (hX : 30 * d ≤ X) :
    BelowInProof X 22 (2 ^ sqrtLog (50 * d * 2) ^ 2) := by
  have hPowBound_74 : 30 ≤ X := by omega
  have h₁ : sqrtLog (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold sqrtLog
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : BelowInProof X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (BelowInProof.const (a := 2 ^ 26) hPowBound_74 6 (by norm_num))).lamInProof_2 ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

theorem belowInProof_10 (hd : 1 ≤ d) (hX : 30 * d ≤ X) {E : ℕ} (hE : BelowInProof X 4608 E) :
    BelowInProof X (1860000 * d) (logSqrtLog (50 * d) 2 E) := by
  have hPowBound_74 : 30 ≤ X := by omega
  have hc := belowSqrtLog hd hX
  have hc' : BelowInProof X 22 (sqrtLog (50 * d * 2) ^ 2) := hc.lamInProof_2 Nat.lt_two_pow_self.le
  have hb : BelowInProof X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold logSqrtLog
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((BelowInProof.const (a := 4) hPowBound_74 1 (by norm_num)).mul (hc.pow _)).mul
    (((((BelowInProof.const (a := 128 * 2 ^ 3) hPowBound_74 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul
        (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

end ExplicitBounds.CurveHeights
