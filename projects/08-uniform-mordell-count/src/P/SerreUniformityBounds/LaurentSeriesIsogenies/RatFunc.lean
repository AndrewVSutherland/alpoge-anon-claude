module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition3
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.PowIdentity

@[expose] public section

namespace Corollaries

noncomputable def ratFunc_41 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  ratFunc_24 A B * ratFunc_22 (ratFunc_29 A B p x) ^ 2 -
    (ratFunc_29 A B p x ^ 3 + RatFunc.C (icoInProof_4 A p x) * ratFunc_29 A B p x +
      RatFunc.C (icoInProof_3 A B p x))

theorem ratFuncIff {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    RatFuncRatFuncCondition A B p x ↔ ratFunc_41 A B p x = 0 := by
  rw [ratFunc_41, sub_eq_zero]
  rfl

theorem ratFuncEqIco {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    ratFunc_22 (ratFunc_29 A B p x) = 1 + ∑ k ∈ Finset.Ico 1 p,
      (-RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) ^ 2 -
        4 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 3) := by
  rw [ratFunc_29, addIdentity_321, ratFuncEqOne_2, sumIdentity_177]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (RatFunc.X - RatFunc.C (x k) : RatFunc L) ≠ 0 := by
    have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (x k))
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  have h2 : (2 : RatFunc L) * RatFunc.C (x k ^ 3 + A * x k + B) =
      RatFunc.C (2 * (x k ^ 3 + A * x k + B)) := by
    rw [map_mul]
    congr 1
    exact (map_ofNat RatFunc.C 2).symm
  have hd : ratFunc_22 (RatFunc.X - RatFunc.C (x k) : RatFunc L) = 1 := by
    rw [subIdentity_94, ratFuncEqOne_2, ratFuncEqZero, sub_zero]
  rw [addIdentity_321, powIdentity_158 _ _ hs, h2, powIdentity_158 _ _ (pow_ne_zero 2 hs),
    ratFuncEqZero, ratFuncEqZero, powIdentity_170, hd]
  field_simp
  simp only [map_mul, map_ofNat]
  ring

end Corollaries
