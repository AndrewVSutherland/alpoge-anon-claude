import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MinFactorialAckCondition

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

private theorem lcmLeMul (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp
  · exact Nat.le_of_dvd h (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))

private theorem lcmLePow (A b b' f n o j : ℕ) (hA : 512 ≤ A) (hb : b ≤ A)
    (hb' : b' ≤ A) (hf : f ≤ A) (hn : n ≤ A) (ho : o ≤ A) (hj : j ≤ A) :
    4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j ≤ A ^ 19 := by
  have hmb : max b 1 ≤ A := max_le hb (by omega)
  have hMaxEqMaxLe_2 : max b' 1 ≤ A := max_le hb' (by omega)
  have hLcmMax : Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))
      ≤ 4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))) :=
    (lcmLeMul _ _).trans (Nat.mul_le_mul_left _ ((lcmLeMul _ _).trans
      (Nat.mul_le_mul_left _ (lcmLeMul _ _))))
  have hc : 100663296 ≤ A ^ 6 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hA 6)
  calc 4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1))
          (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j
      ≤ 4 * (2 * (4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j := by gcongr
    _ ≤ 4 * (2 * (4 * ((A * (2 * A) * (4 * A)) * (2 * A * (2 * 2))))) *
        (2 * A) * (2 * A * 4 * 12) * (4 * A * (2 * A * 4)) *
        (A * (2 * A) * (4 * A)) * A * A := by gcongr
    _ = 100663296 * A ^ 13 := by ring
    _ ≤ A ^ 6 * A ^ 13 := Nat.mul_le_mul_right _ hc
    _ = A ^ 19 := by ring

theorem hframeAck : AckConditionMinFactorialCondition := by
  intro cardBaseChange hpowImpl hz hCLeHi hframe r k m idealMvPolynomial_2 naturalInProof_57 hr hm hIcoMembership_2 hBInProof_3 g
  have frameInProof_4 : ack 4 (g + 5) ≤ ackInProof_2 r g := ack_mono_left (g + 5) hr
  have hA : 512 ≤ ackInProof_2 r g :=
    le_trans (by norm_num)
      ((cardBaseChange 0).trans ((ack_mono_right 4 (by omega : 0 + 5 ≤ g + 5)).trans frameInProof_4))
  calc lcmMax k m maxCardExp minFactorial_2
          (fun g => expInProof_28 g (minFactorial g)) (fun _ => 4) (fun _ => 12) idealMvPolynomial_2 naturalInProof_57 g
      ≤ ackInProof_2 r g ^ 19 :=
        lcmLePow _ _ _ _ _ _ _ hA ((hz g).trans frameInProof_4) ((hCLeHi g).trans frameInProof_4)
          ((hframe g).trans frameInProof_4) (hm g) (hIcoMembership_2 g) (hBInProof_3 g)
    _ ≤ ackInProof_2 r g ^ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ ackInProof_2 (r + 15) g := hpowImpl r (g + 5) (ackInProof_2 r g) 5 le_rfl

end Arithmetic.AbelianHeights

