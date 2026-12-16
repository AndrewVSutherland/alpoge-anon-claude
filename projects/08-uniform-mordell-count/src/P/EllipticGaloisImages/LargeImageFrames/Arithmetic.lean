import P.EllipticGaloisImages.LargeImageFrames.Bound

namespace Arithmetic.SubTranscendentalCondition.GroundNumberFieldCondition_7

open Corollaries

def logInProof_137 (d D : ℕ) : ℕ := 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + Nat.log 2 D) ^ 120

theorem powBoundInProof_369 {T K c d A L : ℕ} (hT : T ≤ A) (hK : K ≤ A) (hc : c ≤ A) (hd : 120 * d + 1 ≤ A)
    (hA : 202 ≤ A) (hL : 1 ≤ L) :
    T + 120 * d + 1 + K + c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 256 * L ^ 120 := by
  have hCoeffMemL : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
  have h1 : 2 * (d + 100 * A * L) ≤ A ^ 2 * L := by
    have : 202 * (A * L) ≤ A * (A * L) := Nat.mul_le_mul_right _ hA
    calc 2 * (d + 100 * A * L) = 2 * d + 200 * (A * L) := by ring
      _ ≤ A * (A * L) := by omega
      _ = A ^ 2 * L := by ring
  have h2 : c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 241 * L ^ 120 :=
    calc _ ≤ A * (A ^ 2 * L) ^ 120 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 _)
      _ = A ^ 241 * L ^ 120 := by ring
  have h3 : A ≤ A ^ 241 * L ^ 120 :=
    (Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
  have h4 : 4 * (A ^ 241 * L ^ 120) ≤ A ^ 15 * (A ^ 241 * L ^ 120) :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) A))
  calc _ ≤ 4 * (A ^ 241 * L ^ 120) := by omega
    _ ≤ A ^ 15 * (A ^ 241 * L ^ 120) := h4
    _ = A ^ 256 * L ^ 120 := by ring

def arithmeticInProof_50 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem powLePowRightLe {m n : ℕ} (h : m ≤ n) : arithmeticInProof_50 m ≤ arithmeticInProof_50 n :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem corollariesEqArithmetic_4 : corollariesInProof_38 = arithmeticInProof_50 2170 := rfl

theorem logBound_492 {c d D E : ℕ} (hK : (c * 2 ^ 120 * (42 * 120) ^ (21 * 120)) ^ 2 ≤ arithmeticInProof_50 17)
    (hc : c ≤ arithmeticInProof_50 17) (hE : 2170 ≤ E) (hd : 120 * d + 1 ≤ E) :
    explicitInequalities_3 c 120 d (arithmeticInProof_50 E) D ≤ arithmeticInProof_50 (E + 8) * (2 + Nat.log 2 D) ^ 120 := by
  have depInProof_132 := powLePowRightLe (show 17 ≤ E by omega)
  have hEE : E ≤ arithmeticInProof_50 E := (Nat.lt_two_pow_self (n := E)).le.trans Nat.lt_two_pow_self.le
  have h8Impl : arithmeticInProof_50 (E + 8) = arithmeticInProof_50 E ^ 256 := by
    unfold arithmeticInProof_50
    rw [pow_add 2 E 8, pow_mul]
    norm_num
  rw [h8Impl]
  exact powBoundInProof_369 (corollariesEqArithmetic_4.le.trans (powLePowRightLe hE)) (hK.trans depInProof_132) (hc.trans depInProof_132)
    (hd.trans hEE) (le_trans (le_trans (by norm_num) hE) hEE) (le_trans one_le_two (Nat.le_add_right _ _))

theorem boundLeLog (d D : ℕ) : bound d D ≤ logInProof_137 d D := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  have hA : arithmeticInProof_156 d 99 = arithmeticInProof_50 (252500 * 2 ^ d) :=
    congrArg arithmeticInProof_50 (by ring : 2500 * 2 ^ d * (99 + 2) = 252500 * 2 ^ d)
  unfold bound
  rw [hA]
  exact logBound_492 (by decide +kernel) (by decide +kernel) (by omega) (by omega)

theorem logInProof_103 : NumberFieldWeierstrassCurveCondition_4 logInProof_137 := fun F _ _ W p hΔ hValueNonneg_31 hp hB hD =>
  boundInProof_6 F W p hΔ hValueNonneg_31 hp ((boundLeLog _ _).trans_lt hB) hD

end Arithmetic.SubTranscendentalCondition.GroundNumberFieldCondition_7
