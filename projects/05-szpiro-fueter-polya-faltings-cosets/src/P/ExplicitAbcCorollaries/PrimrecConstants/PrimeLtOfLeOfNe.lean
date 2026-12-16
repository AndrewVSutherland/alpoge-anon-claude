module
public import P.ExplicitAbcCorollaries.PrimrecConstants.NcardConditionFibCondition
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Arithmetic.IntegerAbcCorollaries

namespace PrimeZModCondition_46

private instance instPrime_2 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem legendreSymIdentity (p : ℕ) (hp : p % 5 ≠ 0) :
    legendreSym 5 p = if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
  rw [legendreSym.mod]
  have hcast : ((p : ℤ) % ((5 : ℕ) : ℤ)) = ((p % 5 : ℕ) : ℤ) := by push_cast; rfl
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [hcast]
  generalize p % 5 = r at hp hlt ⊢
  interval_cases r <;> first | exact absurd rfl hp | decide

end PrimeZModCondition_46

public theorem primeLtOfLeOfNe : PrimeZModCondition_46 := by
  intro p hp hp2 hPBound
  have := Fact.mk hp
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  have hpowImpl : ((legendreSym p 5 : ℤ) : ZMod p) = (5 : ZMod p) ^ (p / 2) := by
    simpa using legendreSym.eq_pow p 5
  have hrec : legendreSym p 5 = legendreSym 5 p := by
    simpa using legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  have hmodImpl : p % 5 ≠ 0 := by
    intro h
    exact hPBound ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
  rw [← hpowImpl, hrec, PrimeZModCondition_46.legendreSymIdentity p hmodImpl]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    push_cast
    exact ZMod.neg_one_ne_one

end Arithmetic.IntegerAbcCorollaries
