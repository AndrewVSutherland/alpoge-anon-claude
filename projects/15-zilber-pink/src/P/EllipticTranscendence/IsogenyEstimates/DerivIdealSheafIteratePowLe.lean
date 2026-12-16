import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.C.MaxSynthPendingDepthHDefTheory
open Polynomial WeierstrassCurve.Affine

section Val

variable {submoduleInProof : Type} [Field submoduleInProof] (O : ValuationSubring submoduleInProof)

theorem valuationLeOne_22 (n : ℕ) : O.valuation (n : submoduleInProof) ≤ 1 := by
  simpa using O.valuation_le_one (n : O)

theorem xLeSqrt {a : O.ValueGroup} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_contra h'
  have : 1 < a ^ 2 := one_lt_pow' (not_le.mp h') two_ne_zero
  exact absurd h (not_le.mpr this)

theorem aLtOne_5 {a : O.ValueGroup} (h : a ^ 2 < 1) : a < 1 := by
  by_contra h'
  have : 1 ≤ a ^ 2 := one_le_pow_of_one_le' (not_lt.mp h') 2
  exact absurd h (not_lt.mpr this)

theorem aEqOne {a : O.ValueGroup} (h : a ^ 2 = 1) (h1 : a ≤ 1) : a = 1 := by
  rcases h1.lt_or_eq with h1 | h1
  · have : a ^ 2 < 1 := pow_lt_one' h1 two_ne_zero
    exact absurd h this.ne
  · exact h1

theorem valuationLtOne_24 {a b : submoduleInProof} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hb

theorem valuationLtOne_16 {a b : submoduleInProof} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [mul_comm]; exact valuationLtOne_24 O hb ha

theorem mulLeMax {a b : submoduleInProof} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem derivIdealSheafIterate_pow_le {a : submoduleInProof} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

theorem valuationLtOne_19 {a b : submoduleInProof} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)

theorem coordLeWithZero {a b : submoduleInProof} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le ha hb)

theorem add_memInProof {a b : submoduleInProof} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le ha hb)

theorem bEqOne_4 {a b : O.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  rcases hb.lt_or_eq with hb | hb
  · have := mul_lt_one_of_lt_of_le hb ha
    rw [mul_comm] at this
    exact absurd h this.ne
  · exact hb

theorem valuationIdentity_205 {n : ℕ} (h : O.valuation (2 * (n : submoduleInProof)) = 1) :
    O.valuation (2 : submoduleInProof) = 1 ∧ O.valuation (n : submoduleInProof) = 1 := by
  have h2 : O.valuation (2 : submoduleInProof) ≤ 1 := by simpa using valuationLeOne_22 O 2
  rw [map_mul] at h
  refine ⟨bEqOne_4 O (valuationLeOne_22 O n) h2 ?_, bEqOne_4 O h2 (valuationLeOne_22 O n) h⟩
  rw [mul_comm]; exact h

end Val

section Poly

variable {submoduleInProof : Type} [Field submoduleInProof]

theorem evalEqArrIdentity_2 (l x : submoduleInProof) : (f l).eval x = x ^ 3 + arrIdentity l * x ^ 2 + l * x := by
  simp only [f, arrIdentity, eval_mul, eval_sub, eval_X, eval_C, eval_one]; ring

variable (O : ValuationSubring submoduleInProof)

theorem valuationLeOne_57 {l : submoduleInProof} (hl : O.valuation l = 1) : O.valuation (arrIdentity l) ≤ 1 := by
  simp only [arrIdentity]; rw [Valuation.map_neg]; exact add_memInProof O (by simp) hl.le

theorem valuationLeOne_2 {l x : submoduleInProof} (hl : O.valuation l = 1) (hx : O.valuation x ≤ 1) :
    O.valuation ((f l).eval x) ≤ 1 := by
  rw [evalEqArrIdentity_2]
  exact add_memInProof O (add_memInProof O (derivIdealSheafIterate_pow_le O hx 3) (mulLeMax O (valuationLeOne_57 O hl) (derivIdealSheafIterate_pow_le O hx 2)))
    (mulLeMax O hl.le hx)

theorem valuationEqOne_28 {l x : submoduleInProof} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hx : O.valuation x ≤ 1) (h : O.valuation ((x ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval x)) :
    O.valuation ((f l).eval x) = 1 := by
  have hf := valuationLeOne_2 O hl hx
  by_contra hNeInProof
  have hlt := lt_of_le_of_ne hf hNeInProof
  have hq : O.valuation (x ^ 2 - l) < 1 := by
    apply aLtOne_5 O
    rw [← map_pow]; exact lt_of_le_of_lt h hlt
  have h1 : O.valuation (1 : submoduleInProof) ≤ 1 := by simp
  have hfe : (f l).eval x = x * (x - 1) * (x - l) := by
    simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  rw [hfe, map_mul, map_mul] at hNeInProof
  by_cases hx0 : O.valuation x = 1
  · by_cases hx1 : O.valuation (x - 1) = 1
    · have hxl : O.valuation (x - l) < 1 :=
        lt_of_le_of_ne (coordLeWithZero O hx hl.le) (fun e => hNeInProof (by rw [hx0, hx1, e, one_mul, one_mul]))
      have e : l * (1 - l) = (x - l) * (x + l) - (x ^ 2 - l) := by ring
      have : O.valuation (l * (1 - l)) < 1 := by
        rw [e]; exact valuationLtOne_19 O (valuationLtOne_24 O hxl (add_memInProof O hx hl.le)) hq
      rw [map_mul, hl, h1l, one_mul] at this
      exact lt_irrefl _ this
    · have hx1Impl : O.valuation (x - 1) < 1 := lt_of_le_of_ne (coordLeWithZero O hx h1) hx1
      have e : 1 - l = (x ^ 2 - l) - (x - 1) * (x + 1) := by ring
      have : O.valuation (1 - l) < 1 := by
        rw [e]; exact valuationLtOne_19 O hq (valuationLtOne_24 O hx1Impl (add_memInProof O hx h1))
      rw [h1l] at this
      exact lt_irrefl _ this
  · have hValueNonneg_37 : O.valuation x < 1 := lt_of_le_of_ne hx hx0
    have e : l = x * x - (x ^ 2 - l) := by ring
    have : O.valuation l < 1 := by
      rw [e]; exact valuationLtOne_19 O (valuationLtOne_24 O hValueNonneg_37 hx) hq
    rw [hl] at this
    exact lt_irrefl _ this

theorem valuationEqOne_124 {l x : submoduleInProof} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hf : (f l).eval x = 0) : O.valuation (3 * x ^ 2 + 2 * arrIdentity l * x + l) = 1 := by
  simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | h <;> rw [h]
  · simpa using hl
  · have e : 3 * (1 : submoduleInProof) ^ 2 + 2 * arrIdentity l * 1 + l = 1 - l := by simp only [arrIdentity]; ring
    rw [e]; exact h1l
  · have e : 3 * l ^ 2 + 2 * arrIdentity l * l + l = -(l * (1 - l)) := by simp only [arrIdentity]; ring
    rw [e, Valuation.map_neg, map_mul, hl, h1l, one_mul]

end Poly

section MvPolynomialPolynomialConstBallData

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof]

omit [CharZero submoduleInProof] [DecidableEq submoduleInProof] in
theorem pointSubmoduleEqEval (l : submoduleInProof) (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT : T ≠ 0) :
    V.pointSubmodule_2 T ^ 2 = (f l).eval (pointSubmodule T) := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    simp only [V.pointSubmodule_2, pointSubmodule, evalEqArrIdentity_2]
    simp only [weierstrassCurveSubmodule] at he
    linear_combination he

theorem pointSubmoduleEqZero_4 {l : submoduleInProof} (T : (weierstrassCurveSubmodule l).toAffine.Point) (h2 : 2 • T = 0) : V.pointSubmodule_2 T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some] at hneg
    obtain ⟨-, hy⟩ := Point.some.inj hneg
    simp only [V.pointSubmodule_2]
    have hy' : y = -y := by simpa [negY, weierstrassCurveSubmodule] using hy
    have isUnitInProof_124 : (2 : submoduleInProof) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp isUnitInProof_124).resolve_left two_ne_zero

omit [CharZero submoduleInProof] [DecidableEq submoduleInProof] in
theorem sIdentity_80 {l : submoduleInProof} (S T : (weierstrassCurveSubmodule l).toAffine.Point) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : pointSubmodule S = pointSubmodule T) : S = T ∨ S = -T := by
  cases S with
  | zero => exact absurd rfl hS
  | some x y hs =>
    cases T with
    | zero => exact absurd rfl hT
    | some x' y' ht =>
      simp only [pointSubmodule] at h
      rcases Y_eq_of_X_eq hs.1 ht.1 h with hy | hy
      · left; subst h; subst hy; rfl
      · right; rw [Point.neg_some]; subst h; simp only [Point.some.injEq, true_and]; exact hy

end MvPolynomialPolynomialConstBallData

theorem submoduleValuationIdentity_3 (h3 : SubmoduleCharZeroCondition_3) : SubmoduleCharZeroCondition_5 := by
  intro submoduleInProof _ _ _ O l n hn h2n hl h1l T hLogBound_39 hT
  have hAlgebraMapNeZero : l ≠ 0 := by rintro rfl; simp at hl
  have hl1Impl : l ≠ 1 := by rintro rfl; simp at h1l
  have submoduleZMod_125 := (valuationIdentity_205 O h2n).2
  have hx := h3 submoduleInProof O.ValueGroup O.valuation l hAlgebraMapNeZero hl1Impl T n hn hLogBound_39 hT
  rw [submoduleZMod_125, one_pow, mul_one, hl, max_self] at hx
  refine ⟨hx, xLeSqrt O ?_⟩
  rw [← map_pow, pointSubmoduleEqEval l T hT]
  exact valuationLeOne_2 O hl hx

theorem submoduleValuationIdentity (h3 : SubmoduleCharZeroCondition_3) (hd : SubmoduleCharZeroCondition_13) : SubmoduleCharZeroCondition_6 := by
  intro submoduleInProof _ _ _ O l n hn h2n hl h1l T hLogBound_39 hT hPowEqLeTrans_3
  have hAlgebraMapNeZero : l ≠ 0 := by rintro rfl; simp at hl
  have hl1Impl : l ≠ 1 := by rintro rfl; simp at h1l
  have hv2Impl := (valuationIdentity_205 O h2n).1
  have hint := submoduleValuationIdentity_3 h3 submoduleInProof O l n hn h2n hl h1l
  have hxTImpl := (hint T hLogBound_39 hT).1
  have h2 := (hint (2 • T) (by rw [smul_comm, hLogBound_39, smul_zero]) hPowEqLeTrans_3).1
  obtain ⟨rEqZero, hx2⟩ := hd submoduleInProof l hAlgebraMapNeZero hl1Impl T hT hPowEqLeTrans_3
  have hEvalNePowNeZero : (4 : submoduleInProof) * (f l).eval (pointSubmodule T) ≠ 0 := mul_ne_zero (by norm_num) rEqZero
  have h4 : O.valuation (4 : submoduleInProof) = 1 := by
    have e : (4 : submoduleInProof) = 2 * 2 := by norm_num
    rw [e, map_mul, hv2Impl, one_mul]
  have key : O.valuation ((pointSubmodule T ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval (pointSubmodule T)) := by
    have e : (pointSubmodule T ^ 2 - l) ^ 2 = pointSubmodule (2 • T) * (4 * (f l).eval (pointSubmodule T)) := by
      rw [hx2]; exact (div_mul_cancel₀ _ hEvalNePowNeZero).symm
    rw [e, map_mul, map_mul, h4, one_mul]
    exact mul_le_of_le_one_left' h2
  have hfu := valuationEqOne_28 O hl h1l hxTImpl key
  rw [← pointSubmoduleEqEval l T hT, map_pow] at hfu
  exact aEqOne O hfu (hint T hLogBound_39 hT).2

theorem submoduleValuationIdentity_2 (h3 : SubmoduleCharZeroCondition_3) (hd : SubmoduleCharZeroCondition_13) (hs : SubmoduleCharZeroCondition_8) : SubmoduleCharZeroCondition_4 := by
  intro submoduleInProof _ _ _ O l n hn h2n hl h1l S T hnS hLogBound_39 hS hT hST submoduleInProof_715
  have hAlgebraMapNeZero : l ≠ 0 := by rintro rfl; simp at hl
  have hl1Impl : l ≠ 1 := by rintro rfl; simp at h1l
  have hv2Impl := (valuationIdentity_205 O h2n).1
  have hint := submoduleValuationIdentity_3 h3 submoduleInProof O l n hn h2n hl h1l
  have hxS := (hint S hnS hS).1
  have hxTImpl := (hint T hLogBound_39 hT).1
  have hp : S + T ≠ 0 := fun h => submoduleInProof_715 (eq_neg_of_add_eq_zero_left h)
  have hm : S - T ≠ 0 := fun h => hST (sub_eq_zero.mp h)
  have hxp := (hint (S + T) (by rw [smul_add, hnS, hLogBound_39, add_zero]) hp).1
  have hxm := (hint (S - T) (by rw [smul_sub, hnS, hLogBound_39, sub_zero]) hm).1
  obtain ⟨-, hsum⟩ := hs submoduleInProof l hAlgebraMapNeZero hl1Impl S T hS hT hST submoduleInProof_715
  have hPointSubmoduleIdentity_2 : (pointSubmodule (S + T) + pointSubmodule (S - T)) * (pointSubmodule S - pointSubmodule T) ^ 2 =
      4 * (f l).eval (pointSubmodule T) + (pointSubmodule S - pointSubmodule T) *
        (2 * (3 * pointSubmodule T ^ 2 + 2 * arrIdentity l * pointSubmodule T + l) + 2 * pointSubmodule T * (pointSubmodule S - pointSubmodule T)) := by
    rw [hsum, evalEqArrIdentity_2]; ring
  have hsle : O.valuation (pointSubmodule S - pointSubmodule T) ≤ 1 := coordLeWithZero O hxS hxTImpl
  have hpmImpl : O.valuation (pointSubmodule (S + T) + pointSubmodule (S - T)) ≤ 1 := add_memInProof O hxp hxm
  have h1 : O.valuation (1 : submoduleInProof) ≤ 1 := by simp
  have hValuationIdentity_95 : O.valuation (3 * pointSubmodule T ^ 2 + 2 * arrIdentity l * pointSubmodule T + l) ≤ 1 :=
    add_memInProof O (add_memInProof O (mulLeMax O (by simpa using valuationLeOne_22 O 3) (derivIdealSheafIterate_pow_le O hxTImpl 2))
      (mulLeMax O (mulLeMax O hv2Impl.le (valuationLeOne_57 O hl)) hxTImpl)) hl.le
  have hgleImpl : O.valuation (2 * (3 * pointSubmodule T ^ 2 + 2 * arrIdentity l * pointSubmodule T + l) + 2 * pointSubmodule T * (pointSubmodule S - pointSubmodule T)) ≤ 1 :=
    add_memInProof O (mulLeMax O hv2Impl.le hValuationIdentity_95) (mulLeMax O (mulLeMax O hv2Impl.le hxTImpl) hsle)
  by_contra hNeInProof
  have hslt : O.valuation (pointSubmodule S - pointSubmodule T) < 1 := lt_of_le_of_ne hsle hNeInProof
  by_cases hPowEqLeTrans_3 : 2 • T = 0
  · have rEqZero : (f l).eval (pointSubmodule T) = 0 := by
      rw [← pointSubmoduleEqEval l T hT, pointSubmoduleEqZero_4 T hPowEqLeTrans_3]; ring
    have hs0 : pointSubmodule S - pointSubmodule T ≠ 0 := fun h => by
      rcases sIdentity_80 S T hS hT (sub_eq_zero.mp h) with h | h
      exacts [hST h, submoduleInProof_715 h]
    have e2 : (pointSubmodule (S + T) + pointSubmodule (S - T)) * (pointSubmodule S - pointSubmodule T) =
        2 * (3 * pointSubmodule T ^ 2 + 2 * arrIdentity l * pointSubmodule T + l) + 2 * pointSubmodule T * (pointSubmodule S - pointSubmodule T) := by
      have := hPointSubmoduleIdentity_2
      rw [rEqZero, mul_zero, zero_add] at this
      apply mul_left_cancel₀ hs0
      linear_combination this
    have e3Impl : 2 * (3 * pointSubmodule T ^ 2 + 2 * arrIdentity l * pointSubmodule T + l) =
        (pointSubmodule (S + T) + pointSubmodule (S - T)) * (pointSubmodule S - pointSubmodule T) - 2 * pointSubmodule T * (pointSubmodule S - pointSubmodule T) := by
      rw [e2]; ring
    have hlt : O.valuation (2 * (3 * pointSubmodule T ^ 2 + 2 * arrIdentity l * pointSubmodule T + l)) < 1 := by
      rw [e3Impl]
      exact valuationLtOne_19 O (valuationLtOne_16 O hpmImpl hslt) (valuationLtOne_16 O (mulLeMax O hv2Impl.le hxTImpl) hslt)
    rw [map_mul, hv2Impl, one_mul, valuationEqOne_124 O hl h1l rEqZero] at hlt
    exact lt_irrefl _ hlt
  · have hfu : O.valuation ((f l).eval (pointSubmodule T)) = 1 := by
      rw [← pointSubmoduleEqEval l T hT, map_pow, submoduleValuationIdentity h3 hd submoduleInProof O l n hn h2n hl h1l T hLogBound_39 hT hPowEqLeTrans_3, one_pow]
    have h4 : O.valuation (4 : submoduleInProof) = 1 := by
      have e : (4 : submoduleInProof) = 2 * 2 := by norm_num
      rw [e, map_mul, hv2Impl, one_mul]
    have e4 : 4 * (f l).eval (pointSubmodule T) = (pointSubmodule (S + T) + pointSubmodule (S - T)) * (pointSubmodule S - pointSubmodule T) ^ 2 -
        (pointSubmodule S - pointSubmodule T) *
          (2 * (3 * pointSubmodule T ^ 2 + 2 * arrIdentity l * pointSubmodule T + l) + 2 * pointSubmodule T * (pointSubmodule S - pointSubmodule T)) := by
      rw [hPointSubmoduleIdentity_2]; ring
    have hlt : O.valuation (4 * (f l).eval (pointSubmodule T)) < 1 := by
      rw [e4]
      refine valuationLtOne_19 O (valuationLtOne_16 O hpmImpl ?_) (valuationLtOne_24 O hslt hgleImpl)
      rw [map_pow]; exact pow_lt_one' hslt two_ne_zero
    rw [map_mul, h4, hfu, one_mul] at hlt
    exact lt_irrefl _ hlt

end IsogenyEstimates.C.MaxSynthPendingDepthHDefTheory
