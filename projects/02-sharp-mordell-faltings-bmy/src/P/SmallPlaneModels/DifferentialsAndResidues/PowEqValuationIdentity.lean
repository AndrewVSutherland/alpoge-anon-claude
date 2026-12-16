module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValueEqZero
public import P.SmallPlaneModels.DifferentialsAndResidues.PowIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable {x : F} (hx : CoeffSubfieldCondition k x)
include hx

private theorem powEqValuationIdentity_2 {y : F} (hy : y ≠ 0) (hd : derivationRatFunc k x y = 1) (b : valuationSubringInProof k F)
    (n : ℤ) : existsPresheafStalk k x b (y ^ n) = if n = -1 then ((b.valuationIdentity y : ℤ) : k) else 0 := by
  have hysImpl : CoeffSubfieldCondition k y := (iffMulIdentityOneIdentity hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      existsPresheafStalk k x b (y ^ n) = if n = -1 then ((b.valuationIdentity y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← valuationIdentityIdentity_12 hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have hn0Impl : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with hSpanIdentity
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact hn0Impl hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have hq0Impl : q ≠ 0 := by rintro rfl; exact hn0Impl (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have baseChangeInProof_6 : subLtOut p x (y ^ n) = subLtOut p y (y ^ n) := by
      have := mulIdentity_165 p hx hysImpl (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have hcart : subLtOut p x (y ^ n) = y ^ (q - 1) := by
      rw [baseChangeInProof_6, hsplit, powEqMul_16 p hysImpl, powEqOne_5 p hysImpl, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 hq0Impl
      nlinarith [hp.two_le]
    have hq1Impl : q - 1 ≠ -1 := fun h => hq0Impl (by omega)
    rw [← powIdentity_63 p hx b, hcart, ih _ hlt (q - 1) rfl]
    simp only [hq1Impl, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : derivationRatFunc k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have hform : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * derivationRatFunc k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [hform, algebraMapEqMul hx, valueEqZero_157 hx, mul_zero]

theorem algebraMapEqValuationIdentity (c : k) (n : ℕ) (b : valuationSubringInProof k F) (hb : 0 < b.valuationIdentity (x - algebraMap k F c)) :
    existsPresheafStalk k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.valuationIdentity (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [valuationSubringInProof.valuationIdentity] at hb
  have hd : derivationRatFunc k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, oneIdentity_3 hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, powEqValuationIdentity_2 hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]


theorem powEqValuationIdentity (n : ℤ) (b : valuationSubringInProof k F) (hb : b.valuationIdentity x < 0) :
    existsPresheafStalk k x b (x ^ n) = if n = -1 then ((b.valuationIdentity x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [valuationSubringInProof.valuationIdentity] at hb
  exact powEqValuationIdentity_2 hx hx0 (oneIdentity_3 hx) b n


end FunctionFieldDifferentials
