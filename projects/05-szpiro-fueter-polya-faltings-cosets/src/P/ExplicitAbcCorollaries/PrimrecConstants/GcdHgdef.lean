module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

private theorem dEqOne_2 {d g : ℕ} (hg : 0 < g) (h : d * g ∣ g) : d = 1 := by
  have h1 : d * g ∣ 1 * g := by rwa [one_mul]
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hg h1)

private theorem mulDvdA {a g A d : ℕ} (ha : a = g * A) (hd : d ∣ A) : d * g ∣ a := by
  rw [ha, mul_comm g A]
  exact Nat.mul_dvd_mul_right hd g

theorem gcdHgdef : ArithmeticExplicitInequalities_7 := by
  intro N a b a' b' _ ha _ _ _ h
  set g := Nat.gcd (Nat.gcd a b) (Nat.gcd a' b') with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hAddBound_25 : g ∣ a' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hGcdDvdRightIdentity_3 : g ∣ b' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have singleIdentity : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
  have evalIdentity : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
  have ea' : a' = g * (a' / g) := (Nat.mul_div_cancel' hAddBound_25).symm
  have eb' : b' = g * (b' / g) := (Nat.mul_div_cancel' hGcdDvdRightIdentity_3).symm
  refine ⟨g, a / g, b / g, a' / g, b' / g, hg, singleIdentity, evalIdentity, ea', eb', ?_, ?_⟩
  · intro d hdA hdB hLiftKaehlerDifferentialIdentity ebInProof
    apply dEqOne_2 hg
    rw [hgdef]
    exact Nat.dvd_gcd (Nat.dvd_gcd (mulDvdA singleIdentity hdA) (mulDvdA evalIdentity hdB))
      (Nat.dvd_gcd (mulDvdA ea' hLiftKaehlerDifferentialIdentity) (mulDvdA eb' ebInProof))
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg N)
    rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← singleIdentity, ← evalIdentity, ← ea', ← eb']
    exact h

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
