module
public import P.ExplicitAbcCorollaries.PrimrecConstants.NcardConditionFibCondition
import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

namespace ArithmeticCondition_521

private lemma zModNeZero_18 {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hpn : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp h)

end ArithmeticCondition_521

open ArithmeticCondition_521 in
theorem hcongrZMod : ArithmeticCondition_521 := by
  intro hcongrImpl hPowEqLeTrans_39 p hp h2 h5
  have := Fact.mk hp
  obtain ⟨hF, hF1Impl⟩ := hcongrImpl p hp h2
  have hRootNeValuation : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zModNeZero_18 hp Nat.prime_two h2
  have hZModDistinct_9 : (5 : ZMod p) ≠ 0 := by
    exact_mod_cast zModNeZero_18 hp Nat.prime_five h5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hSLeUniv : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at h
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hZModDistinct_9 with hu | hu
  · have hmodImpl : p % 5 = 1 ∨ p % 5 = 4 := (hPowEqLeTrans_39 p hp h2 h5).mp hu
    have hidx : wallSunSunIndex p = p - 1 := by simp [wallSunSunIndex, hmodImpl]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu] at hF hF1Impl
    have hFibIdentity_2 : (Nat.fib (p + 1) : ZMod p) = 1 := by
      have h : (2 : ZMod p) * Nat.fib (p + 1) = 2 * 1 := by rw [hF1Impl]; ring
      exact mul_left_cancel₀ hRootNeValuation h
    rw [hSLeUniv, Nat.cast_add, hF] at hFibIdentity_2
    simpa using hFibIdentity_2
  · have hNeInProof : (5 : ZMod p) ^ (p / 2) ≠ 1 := by
      rw [hu]
      intro h
      apply hRootNeValuation
      have : (2 : ZMod p) = 1 - (-1) := by ring
      rw [this, h, sub_self]
    have hmodImpl : ¬ (p % 5 = 1 ∨ p % 5 = 4) := fun h => hNeInProof ((hPowEqLeTrans_39 p hp h2 h5).mpr h)
    have hidx : wallSunSunIndex p = p + 1 := by simp [wallSunSunIndex, hmodImpl]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu, add_neg_cancel] at hF1Impl
    exact (mul_eq_zero.mp hF1Impl).resolve_left hRootNeValuation

end Arithmetic.IntegerAbcCorollaries
