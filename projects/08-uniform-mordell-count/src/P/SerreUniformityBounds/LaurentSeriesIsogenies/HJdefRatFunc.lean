module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.PowIdentity

@[expose] public section

namespace Corollaries

open scoped Polynomial

theorem polynomialInProof_69 : CharZeroPolynomialCondition_2 := by
  intro L _ _ A B α β hΔ
  refine ⟨(2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2) / 2,
    -(3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 2,
    Polynomial.C (2 * A * (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 3) +
      Polynomial.C ((2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2)) * Polynomial.X +
      Polynomial.C (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) *
        Polynomial.X ^ 2, ?_, ?_⟩
  · have hValueNeZero_15 : A ^ 3 * 4 + B ^ 2 * 27 ≠ 0 := by
      rwa [mul_comm (A ^ 3), mul_comm (B ^ 2)]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one]
    field_simp
    ring_nf
  · field_simp
    ring

private lemma ratFuncNeZero_6 {L : Type} [Field L] (e : L) : RatFunc.X - RatFunc.C e ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  intro h
  have h' : Polynomial.X - Polynomial.C e = 0 :=
    RatFunc.algebraMap_injective L (by rw [h, map_zero])
  exact Polynomial.X_sub_C_ne_zero e h'

private lemma ofNatEqZero_2 {L : Type} [Field L] (n : ℕ) [n.AtLeastTwo] :
    ratFunc_22 (OfNat.ofNat n : RatFunc L) = 0 := by
  have h := algebraMapIdentity_283 (OfNat.ofNat n : L[X])
  rw [map_ofNat, Polynomial.derivative_ofNat, map_zero] at h
  exact h

theorem ratFuncIdentity_19 {L : Type} [Field L] (A B : L) :
    ratFunc_22 (ratFunc_24 A B) = 3 * RatFunc.X ^ 2 + RatFunc.C A := by
  unfold ratFunc_24
  rw [addIdentity_321, addIdentity_321, powIdentity_170, mulEqAdd_55, ratFuncEqOne_2,
    ratFuncEqZero, ratFuncEqZero]
  push_cast
  ring

theorem addIdentity_388 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    ratFunc_33 A B (h + k) = ratFunc_33 A B h + ratFunc_33 A B k := by
  unfold ratFunc_33
  rw [addIdentity_321]
  ring

theorem ratFuncIdentity_3 {L : Type} [Field L] (A B c : L) (h : RatFunc L) :
    ratFunc_33 A B (RatFunc.C c * h) = RatFunc.C c * ratFunc_33 A B h := by
  unfold ratFunc_33
  rw [ratFuncIdentity_2]
  ring

theorem subIdentity_148 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    ratFunc_33 A B (h - k) = ratFunc_33 A B h - ratFunc_33 A B k := by
  unfold ratFunc_33
  rw [subIdentity_94]
  ring

theorem sumIdentity_246 {L : Type} [Field L] {ι : Type} (A B : L) (s : Finset ι)
    (h : ι → RatFunc L) :
    ratFunc_33 A B (∑ i ∈ s, h i) = ∑ i ∈ s, ratFunc_33 A B (h i) := by
  unfold ratFunc_33
  rw [sumIdentity_177, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem unfoldMapAdd : CharZeroRatFuncCondition_3 := by
  intro L _ _ A B e
  have hNeInProof := ratFuncNeZero_6 e
  unfold ratFunc_33
  rw [powIdentity_158 _ _ hNeInProof, addIdentityAddNegCancelEq, ofNatEqZero_2, subIdentity_94,
    ratFuncEqOne_2, ratFuncEqZero]
  unfold ratFunc_24
  simp only [map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

theorem valueNeZero_283 {L : Type} [Field L] (A B : L) : ratFunc_24 A B ≠ 0 := by
  have h : ratFunc_24 A B = algebraMap L[X] (RatFunc L)
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    simp [ratFunc_24, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : L[X]) = 0 :=
    RatFunc.algebraMap_injective L (by rw [h0, map_zero])
  have h2 := congrArg (fun q : L[X] => q.coeff 3) h1
  simp at h2

theorem hJdefRatFunc : CharZeroRatFuncCondition_2 := by
  intro L _ _ A B A' B' I U ratFunc_86 hJImpl
  have hf := valueNeZero_283 A B
  set J := ratFunc_22 I with hJdef
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with hGdef
  have hG : G ≠ 0 := by
    rw [← ratFunc_86]
    exact mul_ne_zero hf (pow_ne_zero 2 hJImpl)
  have hcompG : ratFunc_22 G = (3 * I ^ 2 + RatFunc.C A') * J := by
    rw [hGdef, addIdentity_321, addIdentity_321, powIdentity_170, ratFuncIdentity_2,
      ratFuncEqZero]
    push_cast
    ring
  have hD := congrArg ratFunc_22 ratFunc_86
  rw [mulEqAdd_55, powIdentity_170, ratFuncIdentity_19, hcompG] at hD
  have hJ2 : ratFunc_22 J =
      (3 * I ^ 2 + RatFunc.C A' - (3 * RatFunc.X ^ 2 + RatFunc.C A) * J) /
        (2 * ratFunc_24 A B) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hf)]
    apply mul_left_cancel₀ hJImpl
    push_cast at hD
    linear_combination hD
  unfold ratFunc_33
  rw [mulEqAdd_55, powIdentity_158 _ _ hG, polynomialIdentity_59, hcompG, hJ2]
  rw [← ratFunc_86]
  field_simp
  ring

end Corollaries
