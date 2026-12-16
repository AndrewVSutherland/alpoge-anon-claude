module
public import P.GaloisPrimeEstimates.ModulusChanges.ModModOfDvd

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory
open ArithmeticProofFramework ResidueGeometry ZeroFreeHalfPlane.Field

theorem adjoinMembershipIdentity {O : Type} [CommRing O] {D : Type} [Fintype D] {adjoinMembership v' q : ℕ} [NeZero adjoinMembership] [NeZero v']
    [NeZero q] (hq : q = adjoinMembership * v') (b : Module.Basis D ℤ O) (x : expIdentity D q) :
    lieLeNorm b x = lieLeNorm b (zModQ adjoinMembership x) + (adjoinMembership : O) * lieLeNorm b (zMod_18 adjoinMembership v' x) := by
  classical
  simp only [lieLeNorm, zModQ, zMod_18, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlt : (x c).val / adjoinMembership < v' := by
    have h1 : (x c).val < adjoinMembership * v' := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero adjoinMembership)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % adjoinMembership : ℕ) : O) + (adjoinMembership : O) * (((x c).val / adjoinMembership : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [hn]
  ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory
