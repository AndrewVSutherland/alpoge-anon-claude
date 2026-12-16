module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition3

@[expose] public section

namespace Corollaries

open scoped Polynomial

variable {L : Type} [Field L]

private lemma algebraMapNeZero_30 {Q : L[X]} (hQ : Q ≠ 0) : algebraMap L[X] (RatFunc L) Q ≠ 0 := by
  intro h
  apply hQ
  apply RatFunc.algebraMap_injective L
  rw [h, map_zero]

private lemma algebraMapIdentity_304 (r : RatFunc L) :
    r * algebraMap L[X] (RatFunc L) r.denom = algebraMap L[X] (RatFunc L) r.num := by
  have h := RatFunc.num_div_denom r
  rw [div_eq_iff (algebraMapNeZero_30 r.denom_ne_zero)] at h
  exact h.symm

theorem algebraMapIdentity_209 (P Q : L[X]) (hQ : Q ≠ 0) :
    ratFunc_22 (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : RatFunc L,
      r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := ⟨_, rfl⟩
  rw [← hr]
  have hQ' := algebraMapNeZero_30 hQ
  have hd' := algebraMapNeZero_30 r.denom_ne_zero
  have hm := algebraMapIdentity_304 r
  have hq : r * algebraMap L[X] (RatFunc L) Q = algebraMap L[X] (RatFunc L) P := by
    rw [hr, div_mul_cancel₀ _ hQ']
  have key : P * r.denom = r.num * Q := by
    apply RatFunc.algebraMap_injective L
    simp only [map_mul]
    linear_combination (-algebraMap L[X] (RatFunc L) r.denom) * hq +
      algebraMap L[X] (RatFunc L) Q * hm
  have keyImpl : Polynomial.derivative P * r.denom + P * Polynomial.derivative r.denom =
      Polynomial.derivative r.num * Q + r.num * Polynomial.derivative Q := by
    have := congrArg Polynomial.derivative key
    simpa only [Polynomial.derivative_mul] using this
  have e1 := congrArg (algebraMap L[X] (RatFunc L)) key
  have e2 := congrArg (algebraMap L[X] (RatFunc L)) keyImpl
  simp only [map_mul, map_add] at e1 e2
  unfold ratFunc_22
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hQ')]
  linear_combination (-(algebraMap L[X] (RatFunc L) r.denom * algebraMap L[X] (RatFunc L) Q)) * e2 +
    (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom) * algebraMap L[X] (RatFunc L) Q +
      algebraMap L[X] (RatFunc L) r.denom *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) * e1

theorem algebraMapIdentity_406 {r : RatFunc L} {P Q : L[X]} (hQ : Q ≠ 0)
    (h : r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) :
    ratFunc_22 r =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  rw [h]
  exact algebraMapIdentity_209 P Q hQ

theorem algebraMapIdentity_283 (P : L[X]) :
    ratFunc_22 (algebraMap L[X] (RatFunc L) P) =
      algebraMap L[X] (RatFunc L) (Polynomial.derivative P) := by
  rw [algebraMapIdentity_406 (P := P) (Q := 1) one_ne_zero (by rw [map_one, div_one])]
  simp

theorem ratFuncEqZero (c : L) : ratFunc_22 (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, algebraMapIdentity_283]
  simp

theorem ratFuncEqOne_2 : ratFunc_22 (RatFunc.X : RatFunc L) = 1 := by
  rw [← RatFunc.algebraMap_X, algebraMapIdentity_283]
  simp

theorem ratFuncEqZero_7 : ratFunc_22 (0 : RatFunc L) = 0 := by
  have h := algebraMapIdentity_283 (0 : L[X])
  simpa using h

theorem algebraMapEqZero_28 (c : L) :
    ratFunc_22 (algebraMap L (RatFunc L) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply L L[X] (RatFunc L) c, algebraMapIdentity_283]
  simp

private lemma rEqAlgebraMap_4 (r : RatFunc L) :
    r = algebraMap L[X] (RatFunc L) r.num / algebraMap L[X] (RatFunc L) r.denom :=
  (RatFunc.num_div_denom r).symm

theorem addIdentity_321 (r s : RatFunc L) :
    ratFunc_22 (r + s) = ratFunc_22 r + ratFunc_22 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := algebraMapNeZero_30 h1
  have a2 := algebraMapNeZero_30 h2
  have hr := algebraMapIdentity_304 r
  have hs := algebraMapIdentity_304 s
  rw [algebraMapIdentity_406 h1 (rEqAlgebraMap_4 r), algebraMapIdentity_406 h2 (rEqAlgebraMap_4 s),
    algebraMapIdentity_406 (P := r.num * s.denom + s.num * r.denom) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (algebraMapNeZero_30 (mul_ne_zero h1 h2))]
      simp only [map_mul, map_add]
      linear_combination algebraMap L[X] (RatFunc L) s.denom * hr +
        algebraMap L[X] (RatFunc L) r.denom * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem mulEqAdd_55 (r s : RatFunc L) :
    ratFunc_22 (r * s) = ratFunc_22 r * s + r * ratFunc_22 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := algebraMapNeZero_30 h1
  have a2 := algebraMapNeZero_30 h2
  have hr := algebraMapIdentity_304 r
  have hs := algebraMapIdentity_304 s
  have erImpl := rEqAlgebraMap_4 r
  have mvPolynomialSubring := rEqAlgebraMap_4 s
  rw [algebraMapIdentity_406 h1 erImpl, algebraMapIdentity_406 h2 mvPolynomialSubring,
    algebraMapIdentity_406 (P := r.num * s.num) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (algebraMapNeZero_30 (mul_ne_zero h1 h2))]
      simp only [map_mul]
      linear_combination (s * algebraMap L[X] (RatFunc L) s.denom) * hr +
        algebraMap L[X] (RatFunc L) r.num * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  clear erImpl mvPolynomialSubring
  set a := algebraMap L[X] (RatFunc L) r.num
  set b := algebraMap L[X] (RatFunc L) r.denom
  set c := algebraMap L[X] (RatFunc L) s.num
  set d := algebraMap L[X] (RatFunc L) s.denom
  set a' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num)
  set b' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)
  set c' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.num)
  set d' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.denom)
  clear_value a b c d a' b' c' d'
  rw [show r = a / b by rw [eq_div_iff a1]; exact hr,
    show s = c / d by rw [eq_div_iff a2]; exact hs]
  field_simp
  ring

theorem ratFuncIdentity_2 (c : L) (r : RatFunc L) :
    ratFunc_22 (RatFunc.C c * r) = RatFunc.C c * ratFunc_22 r := by
  rw [mulEqAdd_55, ratFuncEqZero, zero_mul, zero_add]

theorem addIdentityAddNegCancelEq (r : RatFunc L) : ratFunc_22 (-r) = -ratFunc_22 r := by
  have h := addIdentity_321 r (-r)
  rw [add_neg_cancel, ratFuncEqZero_7] at h
  linear_combination -h

theorem subIdentity_94 (r s : RatFunc L) :
    ratFunc_22 (r - s) = ratFunc_22 r - ratFunc_22 s := by
  rw [sub_eq_add_neg, addIdentity_321, addIdentityAddNegCancelEq, ← sub_eq_add_neg]

theorem sumIdentity_177 {ι : Type} (s : Finset ι) (f : ι → RatFunc L) :
    ratFunc_22 (∑ i ∈ s, f i) = ∑ i ∈ s, ratFunc_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ratFuncEqZero_7]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_321, ih]

theorem powIdentity_170 (r : RatFunc L) (n : ℕ) :
    ratFunc_22 (r ^ n) = n * r ^ (n - 1) * ratFunc_22 r := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap L[X] (RatFunc L)), algebraMapIdentity_283]
    simp
  | succ n ih =>
    rw [pow_succ, mulEqAdd_55, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem polynomialIdentity_59 (I : RatFunc L) (P : L[X]) :
    ratFunc_22 (Polynomial.aeval I P) =
      Polynomial.aeval I (Polynomial.derivative P) * ratFunc_22 I := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, addIdentity_321, hP, hQ, Polynomial.derivative_add, map_add,
      add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      mulEqAdd_55, powIdentity_170, algebraMapEqZero_28]
    simp only [map_mul, map_natCast]
    ring

theorem powIdentity_158 (r s : RatFunc L) (hs : s ≠ 0) :
    ratFunc_22 (r / s) = (ratFunc_22 r * s - r * ratFunc_22 s) / s ^ 2 := by
  have h := mulEqAdd_55 (r / s) s
  have hc : r / s * s = r := div_mul_cancel₀ r hs
  rw [hc] at h
  rw [eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination (-s) * h - ratFunc_22 s * hc

end Corollaries
