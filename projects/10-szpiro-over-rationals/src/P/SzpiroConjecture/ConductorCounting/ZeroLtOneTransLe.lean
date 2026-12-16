module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds Real

private theorem natAbsCastNatAbs {A B : ℤ} {X : ℝ} (hred : PrimeCondition A B)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : negCubicDiscr A B ≠ 0)
    (hN : (natAbsPrimeFactors_2 A B : ℝ) ≤ X) (toIntegerInProof : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    PrimeConditionCondition X (X ^ 2) A B := by
  refine ⟨hred, hA, hB, hD, hN, ?_⟩
  have h : ((|A| ^ 3 : ℤ) : ℝ) = ((A.natAbs ^ 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs]; rfl
  calc X ^ 2 ≤ ((A.natAbs ^ 3 : ℕ) : ℝ) := h ▸ toIntegerInProof.le
    _ ≤ integralExistsLift A B := by exact_mod_cast le_max_left _ _

theorem zeroLtOneTransLe : CardConditionCondition_27 := by
  intro liftCondition_217 C hC n X hX S hS
  have hClosedBallMembership : 0 < X := zero_lt_one.trans_le hX
  have hA0Impl : ∀ q ∈ S, q.1 ≠ 0 := fun q hq h => by
    have := (hS q hq).2.2.2
    rw [h] at this
    norm_num at this
    nlinarith
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hFilterIdentity_7 := liftCondition_217 n X hX (S.filter fun q => q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq).1, Or.inr hB, (hS q hq).2.1, (hS q hq).2.2.1⟩
  have hOneLePowIdentity_8 := hC n X (X ^ 2) hX (one_le_pow₀ hX) (S.filter fun q => ¬q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact natAbsCastNatAbs (hS q hq).1 (hA0Impl q hq) hB (hS q hq).2.1 (hS q hq).2.2.1
      (hS q hq).2.2.2
  have hpowImpl : X ^ ((1 : ℝ) / 2 + ε) ≤ X ^ ((2 : ℝ) / 3 + ε) :=
    rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hPowIdentity_932 : C n * X ^ (1 + ε) * (X ^ 2) ^ (-(1 : ℝ) / 6) = C n * X ^ ((2 : ℝ) / 3 + ε) := by
    rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul hClosedBallMembership.le, ← rpow_add hClosedBallMembership]
    congr 2
    push_cast
    ring
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun q : ℤ × ℤ => q.2 = 0]
  push_cast
  calc _ ≤ (corollariesInProof_21 n : ℝ) * X ^ ((1 : ℝ) / 2 + ε) + C n * X ^ ((2 : ℝ) / 3 + ε) :=
        add_le_add hFilterIdentity_7 (hPowIdentity_932 ▸ hOneLePowIdentity_8)
    _ ≤ _ := by
      rw [add_mul]
      gcongr

end Corollaries.ConductorCount
