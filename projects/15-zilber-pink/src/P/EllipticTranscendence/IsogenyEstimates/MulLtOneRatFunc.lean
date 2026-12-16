import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.V.IdealXDenomDvdTheory

open Polynomial

noncomputable section

section AlgImpl

variable {submoduleInProof : Type} [Field submoduleInProof]

local notation "alg" => algebraMap submoduleInProof[X] (RatFunc submoduleInProof)

theorem algebraMapIdentity_195 (p q : submoduleInProof[X]) (hq : q ≠ 0) :
    (alg p / alg q).num * q = p * (alg p / alg q).denom := by
  have h := RatFunc.num_div_denom (alg p / alg q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq)] at h
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective submoduleInProof[X] (RatFunc submoduleInProof) h

theorem algIdentity_3 (p q : submoduleInProof[X]) (hq : q ≠ 0) :
    IsogenyEstimates.ratFuncSubmodule_3 (alg p / alg q) = alg (derivative p * q - p * derivative q) / (alg q) ^ 2 := by
  set z := alg p / alg q
  have h1 := algebraMapIdentity_195 p q hq
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero _
  unfold IsogenyEstimates.ratFuncSubmodule_3
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h2 - (derivative z.denom * q + z.denom * derivative q) * h1

theorem rep (z : RatFunc submoduleInProof) : z = alg z.num / alg z.denom := (RatFunc.num_div_denom z).symm

theorem addIdentity_690 (x y : RatFunc submoduleInProof) :
    IsogenyEstimates.ratFuncSubmodule_3 (x + y) = IsogenyEstimates.ratFuncSubmodule_3 x + IsogenyEstimates.ratFuncSubmodule_3 y := by
  have hx := RatFunc.denom_ne_zero x
  have hy := RatFunc.denom_ne_zero y
  have e : x + y = alg (x.num * y.denom + y.num * x.denom) / alg (x.denom * y.denom) := by
    conv_lhs => rw [rep x, rep y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hx) (RatFunc.algebraMap_ne_zero hy)]
    simp only [map_add, map_mul]
    ring
  have ex : IsogenyEstimates.ratFuncSubmodule_3 x = IsogenyEstimates.ratFuncSubmodule_3 (alg x.num / alg x.denom) := by rw [← rep x]
  have eyImpl : IsogenyEstimates.ratFuncSubmodule_3 y = IsogenyEstimates.ratFuncSubmodule_3 (alg y.num / alg y.denom) := by rw [← rep y]
  rw [e, ex, eyImpl, algIdentity_3 _ _ hx, algIdentity_3 _ _ hy, algIdentity_3 _ _ (mul_ne_zero hx hy)]
  have hx' := RatFunc.algebraMap_ne_zero hx
  have hy' := RatFunc.algebraMap_ne_zero hy
  simp only [derivative_mul, derivative_add, map_add, map_mul, map_sub]
  field_simp
  ring

theorem ratFuncEqZero_8 : IsogenyEstimates.ratFuncSubmodule_3 (0 : RatFunc submoduleInProof) = 0 := by
  simp [IsogenyEstimates.ratFuncSubmodule_3]

def ratFuncSubmodule_5 : RatFunc submoduleInProof →+ RatFunc submoduleInProof where
  toFun := IsogenyEstimates.ratFuncSubmodule_3
  map_zero' := ratFuncEqZero_8
  map_add' := addIdentity_690

theorem ratFuncEqEval_3 {L : Type} [Field L] (φ : submoduleInProof →+* L) (s : L) (r : RatFunc submoduleInProof) (p q : submoduleInProof[X])
    (hr : r * alg q = alg p) (hs : q.eval₂ φ s ≠ 0) :
    RatFunc.eval φ s r = p.eval₂ φ s / q.eval₂ φ s := by
  have hq : q ≠ 0 := by rintro rfl; simp at hs
  have hr' : r = alg p / alg q := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq)]; exact hr
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, hr'⟩
  have hds : r.denom.eval₂ φ s ≠ 0 := fun h0 =>
    hs (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ s hdvd h0)
  have h1 : r.num * q = p * r.denom := by rw [hr']; exact algebraMapIdentity_195 p q hq
  unfold RatFunc.eval
  rw [div_eq_div_iff hds hs, ← eval₂_mul, ← eval₂_mul, h1]

end AlgImpl

section CardSubringZModCondition

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof]

local notation "alg" => algebraMap submoduleInProof[X] (RatFunc submoduleInProof)
local notation "valueEqZero_758" => algebraMap submoduleInProof (RatFunc submoduleInProof)

variable (l : submoduleInProof) (C : AddSubgroup (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) [Finite C]

theorem tSubsetS : (IsogenyEstimates.toAffinePoint_12 l C).Finite := (Set.toFinite (C : Set (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point)).sdiff

def toAffinePoint_9 : Finset (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point := (tSubsetS l C).toFinset

theorem iffMulLtOne {T : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point} : T ∈ toAffinePoint_9 l C ↔ T ∈ IsogenyEstimates.toAffinePoint_12 l C := by
  simp [toAffinePoint_9]

theorem pointSubmoduleIdentity_5 : IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C = ∏ T ∈ toAffinePoint_9 l C, (X - Polynomial.C (IsogenyEstimates.pointSubmodule T)) := by
  unfold IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 toAffinePoint_9
  exact finprod_mem_eq_finite_toFinset_prod _ (tSubsetS l C)

theorem valueNeZero_340 : IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ≠ 0 := by
  rw [pointSubmoduleIdentity_5]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => X_sub_C_ne_zero _

theorem evalEqPointSubmodule {L : Type} [Field L] (φ : submoduleInProof →+* L) (s : L) :
    (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C).eval₂ φ s = ∏ T ∈ toAffinePoint_9 l C, (s - φ (IsogenyEstimates.pointSubmodule T)) := by
  rw [pointSubmoduleIdentity_5, eval₂_finsetProd]
  simp

def term (T : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) : RatFunc submoduleInProof :=
  valueEqZero_758 ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) / (RatFunc.X - valueEqZero_758 (IsogenyEstimates.pointSubmodule T)) +
    2 * valueEqZero_758 ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T)) / (RatFunc.X - valueEqZero_758 (IsogenyEstimates.pointSubmodule T)) ^ 2

theorem submoduleZModEqRatFunc : IsogenyEstimates.V.submoduleZMod_4 l C = RatFunc.X + ∑ T ∈ toAffinePoint_9 l C, term l T := by
  unfold IsogenyEstimates.V.submoduleZMod_4 toAffinePoint_9
  rw [finsum_mem_eq_finite_toFinset_sum _ (tSubsetS l C)]
  rfl

theorem ratFuncEqAlg (c : submoduleInProof) : RatFunc.X - valueEqZero_758 c = alg (X - Polynomial.C c) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem ratFuncNeZero_2 (c : submoduleInProof) : RatFunc.X - valueEqZero_758 c ≠ 0 := by
  rw [ratFuncEqAlg]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem ratFuncIdentity_22 (a b c : submoduleInProof) :
    IsogenyEstimates.ratFuncSubmodule_3 (valueEqZero_758 a / (RatFunc.X - valueEqZero_758 c) + 2 * valueEqZero_758 b / (RatFunc.X - valueEqZero_758 c) ^ 2) =
      -(valueEqZero_758 a / (RatFunc.X - valueEqZero_758 c) ^ 2 + 4 * valueEqZero_758 b / (RatFunc.X - valueEqZero_758 c) ^ 3) := by
  have hq : (X - Polynomial.C c) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h0 : RatFunc.X - RatFunc.C c ≠ 0 := by
    have := ratFuncNeZero_2 (submoduleInProof := submoduleInProof) c; simpa using this
  have e : valueEqZero_758 a / (RatFunc.X - valueEqZero_758 c) + 2 * valueEqZero_758 b / (RatFunc.X - valueEqZero_758 c) ^ 2 =
      alg (Polynomial.C a * (X - Polynomial.C c) + 2 * Polynomial.C b) /
        alg ((X - Polynomial.C c) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e, algIdentity_3 _ _ hq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_pow, derivative_ofNat, map_zero, map_one, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem submoduleZModEqDerivative : IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C) = 1 - ∑ T ∈ toAffinePoint_9 l C,
    (valueEqZero_758 ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) / (RatFunc.X - valueEqZero_758 (IsogenyEstimates.pointSubmodule T)) ^ 2 +
      4 * valueEqZero_758 ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T)) / (RatFunc.X - valueEqZero_758 (IsogenyEstimates.pointSubmodule T)) ^ 3) := by
  have h := map_sum (ratFuncSubmodule_5 (submoduleInProof := submoduleInProof)) (term l) (toAffinePoint_9 l C)
  have hX : IsogenyEstimates.ratFuncSubmodule_3 (RatFunc.X : RatFunc submoduleInProof) = 1 := by
    rw [← RatFunc.algebraMap_X, IsogenyEstimates.algebraMapIdentity_178]; simp
  rw [submoduleZModEqRatFunc, addIdentity_690, hX]
  change 1 + ratFuncSubmodule_5 (∑ T ∈ toAffinePoint_9 l C, term l T) = _
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  exact ratFuncIdentity_22 _ _ _

theorem submoduleZModEqAlg_2 : ∃ N : submoduleInProof[X], IsogenyEstimates.V.submoduleZMod_4 l C * alg (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) = alg N := by
  rw [submoduleZModEqRatFunc, add_mul]
  have hsum : ∃ p : submoduleInProof[X], (∑ T ∈ toAffinePoint_9 l C, term l T) * alg (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) = alg p := by
    refine Finset.sum_induction _ (fun r => ∃ p : submoduleInProof[X], r * alg (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) = alg p)
      ?_ ?_ ?_
    · rintro r1 r2 ⟨p1, h1⟩ ⟨p2, h2⟩
      exact ⟨p1 + p2, by rw [add_mul, h1, h2, map_add]⟩
    · exact ⟨0, by simp⟩
    · intro T hT
      obtain ⟨q, hq⟩ : (X - Polynomial.C (IsogenyEstimates.pointSubmodule T)) ∣ IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C := by
        rw [pointSubmoduleIdentity_5]; exact Finset.dvd_prod_of_mem _ hT
      refine ⟨Polynomial.C ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) * (X - Polynomial.C (IsogenyEstimates.pointSubmodule T)) * q ^ 2
        + 2 * Polynomial.C ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T)) * q ^ 2, ?_⟩
      have h0 : RatFunc.X - RatFunc.C (IsogenyEstimates.pointSubmodule T) ≠ 0 := by
        have := ratFuncNeZero_2 (submoduleInProof := submoduleInProof) (IsogenyEstimates.pointSubmodule T); simpa using this
      rw [hq, term]
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      field_simp
  obtain ⟨p, hp⟩ := hsum
  refine ⟨X * IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2 + p, ?_⟩
  rw [hp, map_add, map_mul, RatFunc.algebraMap_X]

def ratFuncSubmodule : RatFunc submoduleInProof :=
  alg (IsogenyEstimates.f l) * IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C) ^ 2 - aeval (IsogenyEstimates.V.submoduleZMod_4 l C) (IsogenyEstimates.g l C)

theorem evalEqSpanIff {L : Type} [Field L] (φ : submoduleInProof →+* L) (z : L) :
    (IsogenyEstimates.g l C).eval₂ φ z = z ^ 3 + φ (IsogenyEstimates.arrIdentity l) * z ^ 2 + φ (l - 5 * IsogenyEstimates.linearIndependentIff l C) * z +
      φ (-4 * IsogenyEstimates.arrIdentity l * IsogenyEstimates.linearIndependentIff l C - 7 * IsogenyEstimates.spanIff l C) := by
  simp [IsogenyEstimates.g]

theorem aevalEqSpanIff (z : RatFunc submoduleInProof) :
    aeval z (IsogenyEstimates.g l C) = z ^ 3 + valueEqZero_758 (IsogenyEstimates.arrIdentity l) * z ^ 2 + valueEqZero_758 (l - 5 * IsogenyEstimates.linearIndependentIff l C) * z +
      valueEqZero_758 (-4 * IsogenyEstimates.arrIdentity l * IsogenyEstimates.linearIndependentIff l C - 7 * IsogenyEstimates.spanIff l C) := by
  simp [IsogenyEstimates.g]

def submoduleInProof_646 (N E : submoduleInProof[X]) : submoduleInProof[X] := derivative N * E - N * derivative E

def submoduleInProof_557 (N E : submoduleInProof[X]) : submoduleInProof[X] :=
  IsogenyEstimates.f l * submoduleInProof_646 N E ^ 2 -
    (N ^ 3 + Polynomial.C (IsogenyEstimates.arrIdentity l) * N ^ 2 * E + Polynomial.C (l - 5 * IsogenyEstimates.linearIndependentIff l C) * N * E ^ 2 +
      Polynomial.C (-4 * IsogenyEstimates.arrIdentity l * IsogenyEstimates.linearIndependentIff l C - 7 * IsogenyEstimates.spanIff l C) * E ^ 3) * E

theorem submoduleZModEqAlg : ∃ N : submoduleInProof[X],
    IsogenyEstimates.V.submoduleZMod_4 l C * alg (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) = alg N ∧
    IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C) * alg ((IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) ^ 2) = alg (submoduleInProof_646 N (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2)) ∧
    ratFuncSubmodule l C * alg ((IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) ^ 4) = alg (submoduleInProof_557 l C N (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2)) := by
  obtain ⟨N, hN⟩ := submoduleZModEqAlg_2 l C
  have hE0 : IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2 ≠ 0 := pow_ne_zero _ (valueNeZero_340 l C)
  generalize IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2 = E at hN hE0 ⊢
  have hAlgebraMapNeRatFunc : alg E ≠ 0 := RatFunc.algebraMap_ne_zero hE0
  have hX : IsogenyEstimates.V.submoduleZMod_4 l C = alg N / alg E := by rw [eq_div_iff hAlgebraMapNeRatFunc]; exact hN
  have hDerivativeIdentity_3 : IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C) = alg (submoduleInProof_646 N E) / (alg E) ^ 2 := by
    rw [hX, algIdentity_3 _ _ hE0]; rfl
  refine ⟨N, hN, ?_, ?_⟩
  · rw [hDerivativeIdentity_3, (algebraMap submoduleInProof[X] (RatFunc submoduleInProof)).map_pow]; field_simp
  · rw [ratFuncSubmodule, aevalEqSpanIff, hDerivativeIdentity_3, hX, submoduleInProof_557]
    simp only [RingHom.map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp

theorem ratFuncEqEval_2 {L : Type} [Field L] (φ : submoduleInProof →+* L) (s : L) (hs : (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C).eval₂ φ s ≠ 0) :
    RatFunc.eval φ s (ratFuncSubmodule l C) = (IsogenyEstimates.f l).eval₂ φ s * (RatFunc.eval φ s (IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C))) ^ 2 -
      (IsogenyEstimates.g l C).eval₂ φ (RatFunc.eval φ s (IsogenyEstimates.V.submoduleZMod_4 l C)) := by
  obtain ⟨N, hN, hN2, hA⟩ := submoduleZModEqAlg l C
  have hE : (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hs
  have hE2Impl : ((IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  have hMap_7 : ((IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) ^ 4).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  rw [ratFuncEqEval_3 φ s _ _ _ hN hE, ratFuncEqEval_3 φ s _ _ _ hN2 hE2Impl, ratFuncEqEval_3 φ s _ _ _ hA hMap_7, evalEqSpanIff]
  generalize IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2 = E at hE hE2Impl hMap_7 ⊢
  simp only [submoduleInProof_557, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C] at hE2Impl hMap_7 ⊢
  field_simp

end CardSubringZModCondition


section Val

variable {submoduleInProof : Type} [Field submoduleInProof] {L : Type} [Field L] [Algebra submoduleInProof L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap submoduleInProof L

theorem oneBound_275 (hw : ∀ c : submoduleInProof, c ≠ 0 → w (am c) = 1) (c : submoduleInProof) : w (am c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem mul_lt_one' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem logHeightBound (hw : ∀ c : submoduleInProof, c ≠ 0 → w (am c) = 1) (p : submoduleInProof[X]) {a : L} (ha : w a ≤ 1) :
    w (p.eval₂ am a) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (oneBound_275 w hw _) (pow_le_one' ha i)

theorem aevalDistinct (hw : ∀ c : submoduleInProof, c ≠ 0 → w (am c) = 1) (p : submoduleInProof[X]) {a b : L} (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hab : w (a - b) < 1) : w (p.eval₂ am a - p.eval₂ am b) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_one' (oneBound_275 w hw _) (mul_lt_one' ?_ hab)
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem oneStrictBound_37 {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0) : 1 < w ε⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have : w ε⁻¹ * w ε < 1 := mul_lt_one' h hε
  rw [← map_mul, inv_mul_cancel₀ hε0, map_one] at this
  exact lt_irrefl _ this

theorem rankLePow (hw : ∀ c : submoduleInProof, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    (p : submoduleInProof[X]) (hp : p ≠ 0) : 1 ≤ w (p.eval₂ am ε⁻¹) := by
  let _ : Invertible ε⁻¹ := invertibleOfNonzero (inv_ne_zero hε0)
  have h1 := eval₂_reverse_mul_pow am ε⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h1
  have hlc : w (am p.leadingCoeff) = 1 := hw _ (leadingCoeff_ne_zero.mpr hp)
  have h2 : w (p.reverse.eval₂ am ε) = 1 := by
    have hd := aevalDistinct w hw p.reverse (a := ε) (b := 0) hε.le (by simp) (by simpa using hε)
    rw [eval₂_at_zero, coeff_zero_reverse] at hd
    rw [Valuation.map_eq_of_sub_lt w (by rw [hlc]; exact hd), hlc]
  rw [← h1, map_mul, h2, one_mul, map_pow]
  exact one_le_pow₀ (oneStrictBound_37 w hε hε0).le

theorem valuationIdentity_17 {M : Type} [Field M] (ι : RatFunc submoduleInProof →+* M) :
    ∃ V : ValuationSubring M, (∀ c : submoduleInProof, c ≠ 0 → V.valuation (ι (algebraMap submoduleInProof (RatFunc submoduleInProof) c)) = 1) ∧
      V.valuation (ι RatFunc.X) < 1 := by
  classical
  set v0 := (Polynomial.idealX submoduleInProof).valuation (RatFunc submoduleInProof) with hv0Impl
  set intermediateFieldFrame := v0.valuationSubring
  have hmem : ∀ p : submoduleInProof[X], algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p ∈ intermediateFieldFrame := fun p => by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Polynomial.idealX submoduleInProof).valuation_le_one p
  have hX : v0 RatFunc.X < 1 := by
    rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let submoduleZMod_10 : intermediateFieldFrame →+* M := ι.comp intermediateFieldFrame.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing submoduleZMod_10
  refine ⟨V, fun c hc => ?_, ?_⟩
  · have h1 : ∀ c : submoduleInProof, V.valuation (ι (algebraMap submoduleInProof (RatFunc submoduleInProof) c)) ≤ 1 := fun c => by
      rw [ValuationSubring.valuation_le_one_iff]
      have := hV ⟨_, hmem (Polynomial.C c)⟩
      simpa [submoduleZMod_10, RatFunc.algebraMap_C] using this
    have h2 := h1 c⁻¹
    have h3 : V.valuation (ι (algebraMap submoduleInProof (RatFunc submoduleInProof) c)) *
        V.valuation (ι (algebraMap submoduleInProof (RatFunc submoduleInProof) c⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
    by_contra hNeInProof
    have : V.valuation (ι (algebraMap submoduleInProof (RatFunc submoduleInProof) c)) < 1 := lt_of_le_of_ne (h1 c) hNeInProof
    have h4 := mul_lt_one' h2 this
    rw [mul_comm, h3] at h4
    exact lt_irrefl _ h4
  · have hXm : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) Polynomial.X ∈ intermediateFieldFrame := hmem _
    set x0 : intermediateFieldFrame := ⟨_, hXm⟩
    have hnuImpl : ¬ IsUnit x0 := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : (RatFunc.X : RatFunc submoduleInProof) * (b : RatFunc submoduleInProof) = 1 := by
        have := congrArg Subtype.val hb; simpa [x0, RatFunc.algebraMap_X] using this
      have hbv : v0 b ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp b.2
      have h5 := mul_lt_one' hbv hX
      rw [mul_comm, ← map_mul, hb', map_one] at h5
      exact lt_irrefl _ h5
    have hIsUnitEqMapNonunit : ¬ IsUnit (submoduleZMod_10.codRestrict V.toSubring hV x0) := fun h => hnuImpl (hloc.map_nonunit _ h)
    have h6Impl := (V.valuation_lt_one_iff (submoduleZMod_10.codRestrict V.toSubring hV x0)).mp hIsUnitEqMapNonunit
    simpa [submoduleZMod_10, x0, RatFunc.algebraMap_X] using h6Impl

end Val

section mulLtOne_31

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] {L : Type} [Field L] [Algebra submoduleInProof L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap submoduleInProof L

theorem evalEqZero_88 (hw : ∀ c : submoduleInProof, c ≠ 0 → w (am c) = 1) (c : submoduleInProof) : am c ∈ w.integer :=
  oneBound_275 w hw c

theorem subEqMul_11 {ε c : L} (hε0 : ε ≠ 0) (hc : 1 - c * ε ≠ 0) :
    (ε⁻¹ - c)⁻¹ = ε * (1 - c * ε)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm c ε] at hc
  field_simp

theorem mulEqOne_37 {ε c : L} (hε : w ε < 1) (hc : w c ≤ 1) : w (1 - c * ε) = 1 :=
  Valuation.map_one_sub_of_lt w (by rw [map_mul]; exact mul_lt_one' hc hε)

theorem subLtOne_41 (hw : ∀ c : submoduleInProof, c ≠ 0 → w (am c) = 1) (l : submoduleInProof) {ε : L} (hε : w ε < 1)
    (hε0 : ε ≠ 0) {c d η normEqCastGt : L} (hc : w c ≤ 1) (hd : w d ≤ 1)
    (hη : η ^ 2 = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l)) (hd2Impl : d ^ 2 = c * (c - 1) * (c - am l))
    (hxp : normEqCastGt = ((η - d) / (ε⁻¹ - c)) ^ 2 - am (IsogenyEstimates.arrIdentity l) - ε⁻¹ - c) : w (normEqCastGt - c) < 1 := by
  have hu1 := mulEqOne_37 w hε hc
  have hu0 : 1 - c * ε ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set t := (ε⁻¹ - c)⁻¹ with ht
  have hs0 : ε⁻¹ - c ≠ 0 := by
    intro h; apply hu0
    have h' : c = ε⁻¹ := by linear_combination -h
    rw [h', inv_mul_cancel₀ hε0, sub_self]
  have htsImpl : (ε⁻¹ - c) * t = 1 := mul_inv_cancel₀ hs0
  have htv : w t < 1 := by
    rw [ht, subEqMul_11 hε0 hu0, map_mul, map_inv₀, hu1, inv_one, mul_one]; exact hε
  have hl : w (am l) ≤ 1 := oneBound_275 w hw l
  have ha2Impl : am (IsogenyEstimates.arrIdentity l) = -(1 + am l) := by simp [IsogenyEstimates.arrIdentity]
  set A' := 3 * c ^ 2 - 2 * (1 + am l) * c + am l
  set B' := c * (c - 1) * (c - am l)
  have hA' : w A' ≤ 1 := by
    have : A' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have hB' : w B' ≤ 1 := by
    have : B' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have key : normEqCastGt - c = A' * t + 2 * B' * t ^ 2 - 2 * d * (η * t ^ 2) := by
    rw [hxp, div_eq_mul_inv, ← ht, ha2Impl]
    linear_combination t ^ 2 * hη + t ^ 2 * hd2Impl +
      ((ε⁻¹ - c) * ((ε⁻¹ - c) * t + 1) + (3 * c - (1 + am l)) * ((ε⁻¹ - c) * t + 1) + A' * t) * htsImpl
  have hsq : (η * t ^ 2) ^ 2 = t + (3 * c - (1 + am l)) * t ^ 2 + A' * t ^ 3 + B' * t ^ 4 := by
    rw [mul_pow, hη]
    linear_combination (t * (((ε⁻¹ - c) * t) ^ 2 + (ε⁻¹ - c) * t + 1) +
      (3 * c - (1 + am l)) * t ^ 2 * ((ε⁻¹ - c) * t + 1) + A' * t ^ 3) * htsImpl
  have ht2Impl : w (t ^ 2) < 1 := by rw [pow_two, map_mul]; exact mul_lt_one' htv.le htv
  have addBound_7 : w (t ^ 3) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' ht2Impl.le htv
  have idealMembershipAddBound : w (t ^ 4) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' addBound_7.le htv
  have algebraMapInProof_172 : w (η * t ^ 2) < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ w ((η * t ^ 2) ^ 2) := by rw [map_pow]; exact one_le_pow₀ h
    have h2 : w ((η * t ^ 2) ^ 2) < 1 := by
      rw [hsq]
      refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w htv ?_) ?_) ?_
      · rw [map_mul]; exact mul_lt_one' (by
          have : 3 * c - (1 + am l) ∈ w.integer := by
            apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.one_mem, ofNat_mem]
          exact this) ht2Impl
      · rw [map_mul]; exact mul_lt_one' hA' addBound_7
      · rw [map_mul]; exact mul_lt_one' hB' idealMembershipAddBound
    exact absurd h1 (not_le.mpr h2)
  have h2B : w (2 * B') ≤ 1 := by
    have : 2 * B' ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hB'
    exact this
  have h2InProof_3 : w (2 * d) ≤ 1 := by
    have : 2 * d ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hd
    exact this
  rw [key]
  refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (Valuation.map_add_lt w ?_ ?_) ?_)
  · rw [map_mul]; exact mul_lt_one' hA' htv
  · rw [map_mul]; exact mul_lt_one' h2B ht2Impl
  · rw [map_mul]; exact mul_lt_one' h2InProof_3 algebraMapInProof_172

end mulLtOne_31

theorem powIdentity_1193 {L : Type} [Field L] (e T1 T2Impl r1 r2 lL : L) (he : e ≠ 0) :
    e⁻¹ * (e⁻¹ - 1) * (e⁻¹ - lL) * (1 - (T1 * e ^ 2 + 2 * T2Impl * e ^ 3 + e ^ 4 * r2)) ^ 2 -
      ((e⁻¹ * (1 + T1 * e ^ 2 + T2Impl * e ^ 3 + e ^ 4 * r1)) ^ 3 +
        -(1 + lL) * (e⁻¹ * (1 + T1 * e ^ 2 + T2Impl * e ^ 3 + e ^ 4 * r1)) ^ 2 +
        (lL - 5 * T1) * (e⁻¹ * (1 + T1 * e ^ 2 + T2Impl * e ^ 3 + e ^ 4 * r1)) +
        (-4 * -(1 + lL) * T1 - 7 * T2Impl)) = e * (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * T2Impl + r2 * e) + 2 * (1 + lL) * (T2Impl + r1 * e) -
        2 * lL * (T1 + 2 * T2Impl * e + r2 * e ^ 2) +
        (T1 + 2 * T2Impl * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + T2Impl * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + T2Impl * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + T2Impl * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + T2Impl * e + r1 * e ^ 2)) := by
  field_simp
  ring

theorem powMemS_2 {L : Type} [Field L] (S : Subring L) {e T1 T2Impl r1 r2 lL : L} (he : e ∈ S) (h1 : T1 ∈ S)
    (h2 : T2Impl ∈ S) (hr1 : r1 ∈ S) (hr2Impl : r2 ∈ S) (hl : lL ∈ S) : (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * T2Impl + r2 * e) + 2 * (1 + lL) * (T2Impl + r1 * e) -
        2 * lL * (T1 + 2 * T2Impl * e + r2 * e ^ 2) +
        (T1 + 2 * T2Impl * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + T2Impl * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + T2Impl * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + T2Impl * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + T2Impl * e + r1 * e ^ 2)) ∈ S := by
  have n2Impl : (2 : L) ∈ S := ofNat_mem S 2
  have toNNRealSubmodule : (3 : L) ∈ S := ofNat_mem S 3
  have addLePow : (5 : L) ∈ S := ofNat_mem S 5
  have hp : T1 + T2Impl * e + r1 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem h2 he)) (S.mul_mem hr1 (S.pow_mem he 2))
  have hq : T1 + 2 * T2Impl * e + r2 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem (S.mul_mem n2Impl h2) he)) (S.mul_mem hr2Impl (S.pow_mem he 2))
  have hl1Impl : 1 + lL ∈ S := S.add_mem S.one_mem hl
  generalize T1 + T2Impl * e + r1 * e ^ 2 = p at hp ⊢
  generalize T1 + 2 * T2Impl * e + r2 * e ^ 2 = q at hq ⊢
  generalize 1 + lL = m at hl1Impl ⊢
  apply_rules (maxDepth := 100) [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
    Subring.one_mem, Subring.neg_mem]

section mulLtOne_33

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] {L : Type} [Field L] [Algebra submoduleInProof L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap submoduleInProof L

variable (l : submoduleInProof) (C : AddSubgroup (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) [Finite C]

theorem derivativeIdentity_47 : ∑ T ∈ toAffinePoint_9 l C, am ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) = am (IsogenyEstimates.linearIndependentIff l C) := by
  rw [IsogenyEstimates.linearIndependentIff, finsum_mem_eq_finite_toFinset_sum _ (tSubsetS l C), map_sum]; rfl

theorem pointSubmoduleEqSpanIff : ∑ T ∈ toAffinePoint_9 l C, (am (IsogenyEstimates.pointSubmodule T) * am ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) +
    2 * am ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T))) = am (IsogenyEstimates.spanIff l C) := by
  rw [IsogenyEstimates.spanIff, finsum_mem_eq_finite_toFinset_sum _ (tSubsetS l C), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem evalLtOne_5 (hw : ∀ c : submoduleInProof, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    {mulLtOne_34 mulLtOne_32 : L}
    (hX : mulLtOne_34 = ε⁻¹ + ∑ T ∈ toAffinePoint_9 l C, (am ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) / (ε⁻¹ - am (IsogenyEstimates.pointSubmodule T)) +
      2 * am ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T)) / (ε⁻¹ - am (IsogenyEstimates.pointSubmodule T)) ^ 2))
    (hDerivativeIdentity_3 : mulLtOne_32 = 1 - ∑ T ∈ toAffinePoint_9 l C, (am ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) / (ε⁻¹ - am (IsogenyEstimates.pointSubmodule T)) ^ 2 +
      4 * am ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T)) / (ε⁻¹ - am (IsogenyEstimates.pointSubmodule T)) ^ 3)) :
    w ((IsogenyEstimates.f l).eval₂ am ε⁻¹ * mulLtOne_32 ^ 2 - (IsogenyEstimates.g l C).eval₂ am mulLtOne_34) < 1 := by
  set A : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point → L := fun T => am ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) with hA
  set B : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point → L := fun T => am ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T)) with hB
  set c : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point → L := fun T => am (IsogenyEstimates.pointSubmodule T) with hc
  set u : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point → L := fun T => (1 - c T * ε)⁻¹ with hu
  have hCIdentity_3 : ∀ T, c T ∈ w.integer := fun T => evalEqZero_88 w hw _
  have hAI : ∀ T, A T ∈ w.integer := fun T => evalEqZero_88 w hw _
  have hBI : ∀ T, B T ∈ w.integer := fun T => evalEqZero_88 w hw _
  have hu1 : ∀ T, w (1 - c T * ε) = 1 := fun T => mulEqOne_37 w hε (hCIdentity_3 T)
  have hu0 : ∀ T, 1 - c T * ε ≠ 0 := fun T h => by
    have := hu1 T; rw [h, map_zero] at this; exact zero_ne_one this
  have hIdealGtElim : ∀ T, u T * (1 - c T * ε) = 1 := fun T => inv_mul_cancel₀ (hu0 T)
  have hIntegerIdentity_2 : ∀ T, u T ∈ w.integer := fun T => by
    show w (u T) ≤ 1
    rw [hu, map_inv₀, hu1, inv_one]
  have hinv : ∀ T, (ε⁻¹ - c T)⁻¹ = ε * u T := fun T => subEqMul_11 hε0 (hu0 T)
  set r : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T + 2 * B T * c T * u T * (1 + u T) with hr
  set q : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T * (u T + 2) + 4 * B T * c T * u T * (u T ^ 2 + u T + 1) with hq
  have vMembership_4 : ∀ T, ε * (A T / (ε⁻¹ - c T) + 2 * B T / (ε⁻¹ - c T) ^ 2) =
      A T * ε ^ 2 + (c T * A T + 2 * B T) * ε ^ 3 + ε ^ 4 * r T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (1 + c T * ε) + 2 * B T * ε ^ 3 * (u T + 1)) * hIdealGtElim T
  have valuationStrictBound_4 : ∀ T, A T / (ε⁻¹ - c T) ^ 2 + 4 * B T / (ε⁻¹ - c T) ^ 3 =
      A T * ε ^ 2 + (2 * (c T * A T + 2 * B T)) * ε ^ 3 + ε ^ 4 * q T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (u T * (1 + c T * ε) + 1 + 2 * c T * ε) +
      4 * B T * ε ^ 3 * (u T ^ 2 + u T + 1)) * hIdealGtElim T
  set realInProof_37 := ∑ T ∈ toAffinePoint_9 l C, r T
  set impCastHomEq := ∑ T ∈ toAffinePoint_9 l C, q T
  have algebraMapInProof_148 : realInProof_37 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show r T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, hCIdentity_3, hIntegerIdentity_2]
  have algebraMapInProof_151 : impCastHomEq ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show q T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, hCIdentity_3, hIntegerIdentity_2]
  have e1 : ∑ T ∈ toAffinePoint_9 l C, A T = am (IsogenyEstimates.linearIndependentIff l C) := derivativeIdentity_47 l C
  have e2 : ∑ T ∈ toAffinePoint_9 l C, (c T * A T + 2 * B T) = am (IsogenyEstimates.spanIff l C) := pointSubmoduleEqSpanIff l C
  have hOneStrictBound_4 : mulLtOne_34 = ε⁻¹ * (1 + am (IsogenyEstimates.linearIndependentIff l C) * ε ^ 2 + am (IsogenyEstimates.spanIff l C) * ε ^ 3 + ε ^ 4 * realInProof_37) := by
    have h1 : ε * mulLtOne_34 = 1 + am (IsogenyEstimates.linearIndependentIff l C) * ε ^ 2 + am (IsogenyEstimates.spanIff l C) * ε ^ 3 + ε ^ 4 * realInProof_37 := by
      rw [hX, mul_add, mul_inv_cancel₀ hε0, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun T _ => vMembership_4 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, e1, e2]
      ring
    rw [← h1]; field_simp
  have hSpanIffIdentity : mulLtOne_32 = 1 - (am (IsogenyEstimates.linearIndependentIff l C) * ε ^ 2 + 2 * am (IsogenyEstimates.spanIff l C) * ε ^ 3 + ε ^ 4 * impCastHomEq) := by
    rw [hDerivativeIdentity_3, Finset.sum_congr rfl fun T _ => valuationStrictBound_4 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
  have hf : (IsogenyEstimates.f l).eval₂ am ε⁻¹ = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l) := by simp [IsogenyEstimates.f]
  have h2 : am (IsogenyEstimates.arrIdentity l) = -(1 + am l) := by simp [IsogenyEstimates.arrIdentity]
  have h3 : am (l - 5 * IsogenyEstimates.linearIndependentIff l C) = am l - 5 * am (IsogenyEstimates.linearIndependentIff l C) := by
    simp only [map_sub, map_mul, map_ofNat]
  have h4 : am (-4 * IsogenyEstimates.arrIdentity l * IsogenyEstimates.linearIndependentIff l C - 7 * IsogenyEstimates.spanIff l C) =
      -4 * -(1 + am l) * am (IsogenyEstimates.linearIndependentIff l C) - 7 * am (IsogenyEstimates.spanIff l C) := by
    simp only [map_sub, map_mul, map_neg, map_add, map_one, map_ofNat, IsogenyEstimates.arrIdentity]
  rw [evalEqSpanIff, hf, h2, h3, h4, hOneStrictBound_4, hSpanIffIdentity, powIdentity_1193 _ _ _ _ _ _ hε0, map_mul, mul_comm]
  refine mul_lt_one' ?_ hε
  have coefficientNormInProof : am (IsogenyEstimates.linearIndependentIff l C) ∈ w.integer := evalEqZero_88 w hw _
  have hT2Impl : am (IsogenyEstimates.spanIff l C) ∈ w.integer := evalEqZero_88 w hw _
  have hAlgebraMapEqLL : am l ∈ w.integer := evalEqZero_88 w hw _
  have hIccEqNNReal : ε ∈ w.integer := hε.le
  generalize am (IsogenyEstimates.linearIndependentIff l C) = T1 at coefficientNormInProof ⊢
  generalize am (IsogenyEstimates.spanIff l C) = T2Impl at hT2Impl ⊢
  generalize am l = lL at hAlgebraMapEqLL ⊢
  generalize realInProof_37 = r1 at algebraMapInProof_148 ⊢
  generalize impCastHomEq = r2 at algebraMapInProof_151 ⊢
  generalize ε = e at hIccEqNNReal ⊢
  exact powMemS_2 w.integer hIccEqNNReal coefficientNormInProof hT2Impl algebraMapInProof_148 algebraMapInProof_151 hAlgebraMapEqLL

end mulLtOne_33


section Main

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof]

open WeierstrassCurve WeierstrassCurve.Affine

theorem pointIdentity_14 (l : submoduleInProof) (L : Type) [Field L] [Algebra submoduleInProof L] [DecidableEq L] {x y : submoduleInProof}
    (h : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Nonsingular x y) :
    ∃ h', IsogenyEstimates.V.toAffinePoint l L (Point.some x y h) = Point.some (algebraMap submoduleInProof L x) (algebraMap submoduleInProof L y) h' :=
  ⟨_, rfl⟩

theorem toAffineIffEval (l : submoduleInProof) {L : Type} [Field L] [Algebra submoduleInProof L] (x y : L) :
    ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).Equation x y ↔ y ^ 2 = (IsogenyEstimates.f l).eval₂ (algebraMap submoduleInProof L) x := by
  rw [equation_iff]
  simp only [IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity, IsogenyEstimates.f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, map_zero, map_neg, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

theorem valueEqZero_1274 (mulLtOne_30 : IsogenyEstimates.V.SubmoduleCharZeroCondition_9) (l : submoduleInProof) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1)
    (C : AddSubgroup (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) [Finite C] : ratFuncSubmodule l C = 0 := by
  classical
  let L := AlgebraicClosure (RatFunc submoduleInProof)
  obtain ⟨V, hVc, hEqInProof_39⟩ := valuationIdentity_17 (algebraMap (RatFunc submoduleInProof) L)
  set w := V.valuation
  have hw : ∀ c : submoduleInProof, c ≠ 0 → w (algebraMap submoduleInProof L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply submoduleInProof (RatFunc submoduleInProof) L]; exact hVc c hc
  set ε : L := algebraMap (RatFunc submoduleInProof) L RatFunc.X with univErase_21
  have hε : w ε < 1 := hEqInProof_39
  have hε0 : ε ≠ 0 := by
    rw [univErase_21]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have hMulLtOne_2 : 1 < w ε⁻¹ := oneStrictBound_37 w hε hε0
  have hRepIdentity : ∀ c : submoduleInProof, ε⁻¹ ≠ algebraMap submoduleInProof L c := fun c h => by
    have := oneBound_275 w hw c; rw [← h] at this; exact absurd hMulLtOne_2 (not_lt.mpr this)
  have hinj : ∀ p : submoduleInProof[X], p ≠ 0 → p.eval₂ (algebraMap submoduleInProof L) ε⁻¹ ≠ 0 := fun p hp h => by
    have := rankLePow w hw hε hε0 p hp
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hφ : nonZeroDivisors submoduleInProof[X] ≤ (nonZeroDivisors L).comap (Polynomial.aeval ε⁻¹ : submoduleInProof[X] →ₐ[submoduleInProof] L) := fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, aeval_def]
    exact hinj p (nonZeroDivisors.ne_zero hp)
  set φ := RatFunc.liftAlgHom (Polynomial.aeval ε⁻¹ : submoduleInProof[X] →ₐ[submoduleInProof] L) hφ
  have logHeightLeFinrank : ∀ r, RatFunc.eval (algebraMap submoduleInProof L) ε⁻¹ r = φ r := fun r => by
    rw [RatFunc.liftAlgHom_apply, RatFunc.eval, aeval_def, aeval_def]
  have hMvPolynomialEqMkQ : φ RatFunc.X = ε⁻¹ := by rw [← logHeightLeFinrank, RatFunc.eval_X]
  have hφc : ∀ c, φ (algebraMap submoduleInProof (RatFunc submoduleInProof) c) = algebraMap submoduleInProof L c := fun c => φ.commutes c
  have hXval : RatFunc.eval (algebraMap submoduleInProof L) ε⁻¹ (IsogenyEstimates.V.submoduleZMod_4 l C) = ε⁻¹ + ∑ T ∈ toAffinePoint_9 l C,
      (algebraMap submoduleInProof L ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) / (ε⁻¹ - algebraMap submoduleInProof L (IsogenyEstimates.pointSubmodule T)) +
        2 * algebraMap submoduleInProof L ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T)) / (ε⁻¹ - algebraMap submoduleInProof L (IsogenyEstimates.pointSubmodule T)) ^ 2) := by
    rw [logHeightLeFinrank, submoduleZModEqRatFunc, map_add, map_sum, hMvPolynomialEqMkQ]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [term, map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, hMvPolynomialEqMkQ, hφc]
  have hRatFuncEqSum : RatFunc.eval (algebraMap submoduleInProof L) ε⁻¹ (IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C)) = 1 - ∑ T ∈ toAffinePoint_9 l C,
      (algebraMap submoduleInProof L ((derivative (IsogenyEstimates.f l)).eval (IsogenyEstimates.pointSubmodule T)) / (ε⁻¹ - algebraMap submoduleInProof L (IsogenyEstimates.pointSubmodule T)) ^ 2 +
        4 * algebraMap submoduleInProof L ((IsogenyEstimates.f l).eval (IsogenyEstimates.pointSubmodule T)) / (ε⁻¹ - algebraMap submoduleInProof L (IsogenyEstimates.pointSubmodule T)) ^ 3) := by
    rw [logHeightLeFinrank, submoduleZModEqDerivative, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, hMvPolynomialEqMkQ, hφc]
  have aevalInProof_89 : (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C).eval₂ (algebraMap submoduleInProof L) ε⁻¹ ≠ 0 := hinj _ (valueNeZero_340 l C)
  have hR : w (RatFunc.eval (algebraMap submoduleInProof L) ε⁻¹ (ratFuncSubmodule l C)) < 1 := by
    rw [ratFuncEqEval_2 l C _ _ aevalInProof_89]; exact evalLtOne_5 w l C hw hε hε0 hXval hRatFuncEqSum
  have hPowEqPowLePowRight_3 : (2 : L) ≠ 0 := by
    have := (algebraMap submoduleInProof L).injective.ne (two_ne_zero (α := submoduleInProof)); simpa using this
  have hFromSpecIdentity : (IsogenyEstimates.f l).eval₂ (algebraMap submoduleInProof L) ε⁻¹ =
      ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - algebraMap submoduleInProof L l) := by simp [IsogenyEstimates.f]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((IsogenyEstimates.f l).eval₂ (algebraMap submoduleInProof L) ε⁻¹) two_pos
  rw [hFromSpecIdentity] at hη
  have hValueNonneg_21 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hη
    rcases mul_eq_zero.mp hη.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hRepIdentity 0 (by rw [map_zero]; exact h)
      · exact hRepIdentity 1 (by rw [map_one]; exact sub_eq_zero.mp h)
    · exact hRepIdentity l (sub_eq_zero.mp h)
  have hS : ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).Nonsingular ε⁻¹ η := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [toAffineIffEval, hη, hFromSpecIdentity]
    · simp [IsogenyEstimates.weierstrassCurveSubmodule]
      intro h; apply hValueNonneg_21
      first
        | exact h
        | exact (mul_eq_zero.mp (show (2 : L) * η = 0 by linear_combination h)).resolve_left hPowEqPowLePowRight_3
  let S : ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).Point := .some _ _ hS
  have hSC : ∀ T ∈ C, S ≠ IsogenyEstimates.V.toAffinePoint l L T := by
    intro T _ h
    cases T with
    | zero =>
      have h0 : IsogenyEstimates.V.toAffinePoint l L Point.zero = 0 := map_zero _
      rw [h0] at h
      have hS0 : (Point.some _ _ hS : ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).Point) ≠ 0 := fun h' => by cases h'
      exact hS0 h
    | some x y hT =>
      obtain ⟨h', e⟩ := pointIdentity_14 l L hT
      rw [e] at h
      simp only [S, Point.some.injEq] at h
      exact hRepIdentity x h.1
  have hMap_7 : (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (valueNeZero_340 l C))
  have hDenomEqBy : (ratFuncSubmodule l C).denom ∣ (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2) ^ 4 := by
    obtain ⟨N, -, -, hA⟩ := submoduleZModEqAlg l C
    refine (RatFunc.denom_dvd hMap_7).mpr ⟨submoduleInProof_557 l C N (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2), ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hMap_7)]; exact hA
  have hroots : ∀ T ∈ toAffinePoint_9 l C, (ratFuncSubmodule l C).num.eval (IsogenyEstimates.pointSubmodule T) = 0 := by
    intro T hT
    obtain ⟨hTsubC, hT0Impl⟩ := (iffMulLtOne l C).mp hT
    cases T with
    | zero => exact (hT0Impl rfl).elim
    | some x y hTn =>
      show (ratFuncSubmodule l C).num.eval x = 0
      obtain ⟨hT'', hHconv⟩ := pointIdentity_14 l L hTn
      have hNeInProof : ε⁻¹ ≠ algebraMap submoduleInProof L x := hRepIdentity x
      have haddImpl : S + IsogenyEstimates.V.toAffinePoint l L (.some x y hTn) =
          .some _ _ (nonsingular_add hS hT'' (fun h => hNeInProof h.1)) := by
        rw [hHconv]; exact Point.add_of_X_ne hNeInProof
      have hNonsingularAddIdentity := (toAffineIffEval l _ _).mp (nonsingular_add hS hT'' (fun h => hNeInProof h.1)).1
      have hToAffineAddX : ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).addX ε⁻¹ (algebraMap submoduleInProof L x)
          (((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).slope ε⁻¹ (algebraMap submoduleInProof L x) η (algebraMap submoduleInProof L y)) =
          ((η - algebraMap submoduleInProof L y) / (ε⁻¹ - algebraMap submoduleInProof L x)) ^ 2 -
          algebraMap submoduleInProof L (IsogenyEstimates.arrIdentity l) - ε⁻¹ - algebraMap submoduleInProof L x := by
        rw [slope_of_X_ne hNeInProof]
        simp [IsogenyEstimates.weierstrassCurveSubmodule, WeierstrassCurve.baseChange]
      have hd2Impl : algebraMap submoduleInProof L y ^ 2 = algebraMap submoduleInProof L x * (algebraMap submoduleInProof L x - 1) *
          (algebraMap submoduleInProof L x - algebraMap submoduleInProof L l) := by
        rw [(toAffineIffEval l _ _).mp hT''.1]; simp [IsogenyEstimates.f]
      have hxP : IsogenyEstimates.pointSubmodule (S + IsogenyEstimates.V.toAffinePoint l L (.some x y hTn)) = ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).addX ε⁻¹
          (algebraMap submoduleInProof L x)
          (((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).slope ε⁻¹ (algebraMap submoduleInProof L x) η (algebraMap submoduleInProof L y)) := by
        rw [haddImpl]; rfl
      have hyP : IsogenyEstimates.V.pointSubmodule_2 (S + IsogenyEstimates.V.toAffinePoint l L (.some x y hTn)) = ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).addY ε⁻¹
          (algebraMap submoduleInProof L x) η
          (((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).slope ε⁻¹ (algebraMap submoduleInProof L x) η (algebraMap submoduleInProof L y)) := by
        rw [haddImpl]; rfl
      set normEqCastGt := ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).addX ε⁻¹ (algebraMap submoduleInProof L x)
          (((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).slope ε⁻¹ (algebraMap submoduleInProof L x) η (algebraMap submoduleInProof L y)) with toAffineSlope
      set yp := ((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).addY ε⁻¹ (algebraMap submoduleInProof L x) η
          (((IsogenyEstimates.weierstrassCurveSubmodule l).toAffine⁄L).slope ε⁻¹ (algebraMap submoduleInProof L x) η (algebraMap submoduleInProof L y)) with toAffineSlope_2
      have hPeq := hNonsingularAddIdentity
      have hxp := hToAffineAddX
      have finsuppSingle_53 := subLtOne_41 w hw l hε hε0 (oneBound_275 w hw x) (oneBound_275 w hw y) hη hd2Impl hxp
      have hByIdentity_838 : w normEqCastGt ≤ 1 := by
        have : normEqCastGt = algebraMap submoduleInProof L x + (normEqCastGt - algebraMap submoduleInProof L x) := by ring
        rw [this]
        exact le_trans (Valuation.map_add w _ _) (max_le (oneBound_275 w hw x) finsuppSingle_53.le)
      have hEvalDistinct_15 : (IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C).eval₂ (algebraMap submoduleInProof L) normEqCastGt ≠ 0 := by
        rw [evalEqPointSubmodule, Finset.prod_ne_zero_iff]
        intro T' hT' h0
        obtain ⟨hHTInProof_10, hValueNeZero_25⟩ := (iffMulLtOne l C).mp hT'
        cases T' with
        | zero => exact hValueNeZero_25 rfl
        | some x' y' h' =>
          obtain ⟨h'', hHPointIdentity⟩ := pointIdentity_14 l L h'
          have hx' : normEqCastGt = algebraMap submoduleInProof L x' := sub_eq_zero.mp h0
          have aMemB := (Point.X_eq_iff (h₁ := nonsingular_add hS hT'' (fun h => hNeInProof h.1)) (h₂ := h'')).mp hx'
          rw [← haddImpl, ← hHPointIdentity] at aMemB
          rcases aMemB with h1 | h1
          · apply hSC (Point.some x' y' h' - Point.some x y hTn) (C.sub_mem hHTInProof_10 hTsubC)
            rw [map_sub, ← h1]; abel
          · apply hSC (-(Point.some x' y' h') - Point.some x y hTn) (C.sub_mem (C.neg_mem hHTInProof_10) hTsubC)
            rw [map_sub, map_neg, ← h1]; abel
      obtain ⟨hv1, hv2Impl⟩ := mulLtOne_30 submoduleInProof l hAlgebraMapNeZero hl1Impl C L S hSC _ hTsubC
      have hxS : IsogenyEstimates.pointSubmodule S = ε⁻¹ := rfl
      have hyS : IsogenyEstimates.V.pointSubmodule_2 S = η := rfl
      rw [hxP, hxS] at hv1
      rw [hxP, hyP, hxS, hyS] at hv2Impl
      have hf2 : (IsogenyEstimates.f l).eval₂ (algebraMap submoduleInProof L) normEqCastGt *
          (RatFunc.eval (algebraMap submoduleInProof L) normEqCastGt (IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C))) ^ 2 =
          (IsogenyEstimates.f l).eval₂ (algebraMap submoduleInProof L) ε⁻¹ *
          (RatFunc.eval (algebraMap submoduleInProof L) ε⁻¹ (IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C))) ^ 2 := by
        rw [← hPeq, hFromSpecIdentity, ← hη, ← mul_pow, ← mul_pow, hv2Impl]
      have hEvalEqAlgebraMap_2 : RatFunc.eval (algebraMap submoduleInProof L) normEqCastGt (ratFuncSubmodule l C) =
          RatFunc.eval (algebraMap submoduleInProof L) ε⁻¹ (ratFuncSubmodule l C) := by
        rw [ratFuncEqEval_2 l C _ _ hEvalDistinct_15, ratFuncEqEval_2 l C _ _ aevalInProof_89, hv1, hf2]
      have hDenomDistinct : (ratFuncSubmodule l C).denom.eval₂ (algebraMap submoduleInProof L) normEqCastGt ≠ 0 := by
        intro h
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hDenomEqBy h
        rw [eval₂_pow, eval₂_pow] at this
        exact hEvalDistinct_15 (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
      have hNumIdentity_4 : (ratFuncSubmodule l C).num.eval₂ (algebraMap submoduleInProof L) normEqCastGt =
          RatFunc.eval (algebraMap submoduleInProof L) normEqCastGt (ratFuncSubmodule l C) * (ratFuncSubmodule l C).denom.eval₂ (algebraMap submoduleInProof L) normEqCastGt := by
        unfold RatFunc.eval; rw [div_mul_cancel₀ _ hDenomDistinct]
      have hwA : w ((ratFuncSubmodule l C).num.eval₂ (algebraMap submoduleInProof L) normEqCastGt) < 1 := by
        rw [hNumIdentity_4, map_mul, hEvalEqAlgebraMap_2, mul_comm]
        exact mul_lt_one' (logHeightBound w hw _ hByIdentity_838) hR
      have hdiff := aevalDistinct w hw (ratFuncSubmodule l C).num hByIdentity_838 (oneBound_275 w hw x) finsuppSingle_53
      have hwc : w ((ratFuncSubmodule l C).num.eval₂ (algebraMap submoduleInProof L) (algebraMap submoduleInProof L x)) < 1 := by
        have e : (ratFuncSubmodule l C).num.eval₂ (algebraMap submoduleInProof L) (algebraMap submoduleInProof L x) =
            (ratFuncSubmodule l C).num.eval₂ (algebraMap submoduleInProof L) normEqCastGt -
              ((ratFuncSubmodule l C).num.eval₂ (algebraMap submoduleInProof L) normEqCastGt -
                (ratFuncSubmodule l C).num.eval₂ (algebraMap submoduleInProof L) (algebraMap submoduleInProof L x)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hwA hdiff)
      rw [eval₂_at_apply] at hwc
      by_contra hne0
      rw [hw _ hne0] at hwc
      exact lt_irrefl _ hwc
  have hB0 : (ratFuncSubmodule l C).denom = 1 := by
    by_contra hNeInProof
    have hmonImpl := RatFunc.monic_denom (ratFuncSubmodule l C)
    have hnuImpl : ¬ IsUnit (ratFuncSubmodule l C).denom := fun hu => hNeInProof (hmonImpl.isUnit_iff.mp hu)
    obtain ⟨q, hDegreeOfNeZero, hNatDegreeStrictBound⟩ := WfDvdMonoid.exists_irreducible_factor hnuImpl (RatFunc.denom_ne_zero _)
    have hNormEqDvdMulOfDvdRight : q ∣ ∏ T ∈ toAffinePoint_9 l C, (X - Polynomial.C (IsogenyEstimates.pointSubmodule T)) := by
      have h1 := hNatDegreeStrictBound.trans hDenomEqBy
      rw [← pow_mul] at h1
      have h2 := hDegreeOfNeZero.prime.dvd_of_dvd_pow h1
      rwa [pointSubmoduleIdentity_5] at h2
    obtain ⟨T, hT, hLogLePow_13⟩ := (hDegreeOfNeZero.prime.dvd_finsetProd_iff _).mp hNormEqDvdMulOfDvdRight
    have hassoc := hDegreeOfNeZero.associated_of_dvd (irreducible_X_sub_C _) hLogLePow_13
    have hrtImpl : (X - Polynomial.C (IsogenyEstimates.pointSubmodule T)) ∣ (ratFuncSubmodule l C).denom := hassoc.symm.dvd.trans hNatDegreeStrictBound
    rw [dvd_iff_isRoot] at hrtImpl
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (ratFuncSubmodule l C)
    have h3 := congrArg (Polynomial.eval (IsogenyEstimates.pointSubmodule T)) huv
    have hDenomIdentity : ((ratFuncSubmodule l C).denom).eval (IsogenyEstimates.pointSubmodule T) = 0 := hrtImpl
    rw [eval_add, eval_mul, eval_mul, hroots T hT, hDenomIdentity, eval_one] at h3
    simp at h3
  have isLtInProof_6 : ratFuncSubmodule l C = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (ratFuncSubmodule l C).num := by
    conv_lhs => rw [← RatFunc.num_div_denom (ratFuncSubmodule l C)]
    rw [hB0, map_one, div_one]
  rw [isLtInProof_6] at hR ⊢
  rw [RatFunc.eval_algebraMap] at hR
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hR
  by_contra hNeInProof
  have := rankLePow w hw hε hε0 (ratFuncSubmodule l C).num (fun h => hNeInProof (by rw [h, map_zero]))
  exact absurd hR (not_lt.mpr this)

end Main

end

end IsogenyEstimates.V.IdealXDenomDvdTheory

namespace IsogenyEstimates.V

open Polynomial IsogenyEstimates.V.IdealXDenomDvdTheory

theorem submoduleSubEqZero : IsogenyEstimates.V.SubmoduleCharZeroCondition_17 := by
  intro submoduleInProof _ _ _ l hAlgebraMapNeZero hl1Impl C _
  exact sub_eq_zero.mp (valueEqZero_1274 IsogenyEstimates.V.submoduleAddDistinct l hAlgebraMapNeZero hl1Impl C)

theorem submoduleHcard : IsogenyEstimates.V.SubmoduleCharZeroCondition_10 := by
  intro submoduleInProof _ _ _ l hAlgebraMapNeZero hl1Impl C _
  have hcard : 0 < IsogenyEstimates.valuationIdentity l C := Nat.card_pos
  have hn : (IsogenyEstimates.valuationIdentity l C : submoduleInProof) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hnR : (IsogenyEstimates.valuationIdentity l C : RatFunc submoduleInProof) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have h2aImpl := submoduleSubEqZero submoduleInProof l hAlgebraMapNeZero hl1Impl C
  obtain ⟨N, hN⟩ := submoduleZModEqAlg_2 l C
  have hE0 : IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2 ≠ 0 := pow_ne_zero _ (valueNeZero_340 l C)
  generalize IsogenyEstimates.MvPolynomialIsHomogeneousCondition_2 l C ^ 2 = E at hN hE0
  have hAlgebraMapNeRatFunc : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) E ≠ 0 := RatFunc.algebraMap_ne_zero hE0
  have hX : IsogenyEstimates.V.submoduleZMod_4 l C = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) N / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) E := by
    rw [eq_div_iff hAlgebraMapNeRatFunc]; exact hN
  have hCE : Polynomial.C (IsogenyEstimates.valuationIdentity l C : submoduleInProof) * E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hn) hE0
  have hMvPolynomialIdentity_7 : IsogenyEstimates.V.ratFuncSubmodule_2 l C = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (N + Polynomial.C (IsogenyEstimates.arrIdentity l / 3) * E) /
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (Polynomial.C (IsogenyEstimates.valuationIdentity l C : submoduleInProof) * E) := by
    rw [IsogenyEstimates.V.ratFuncSubmodule_2, hX]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_natCast]
    field_simp
  have hd : IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.ratFuncSubmodule_2 l C) = IsogenyEstimates.ratFuncSubmodule_3 (IsogenyEstimates.V.submoduleZMod_4 l C) / (IsogenyEstimates.valuationIdentity l C : RatFunc submoduleInProof) := by
    rw [hMvPolynomialIdentity_7, algIdentity_3 _ _ hCE, hX, algIdentity_3 _ _ hE0]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_natCast, zero_mul, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      map_natCast, map_zero]
    field_simp
    ring
  have hgh : aeval (IsogenyEstimates.V.ratFuncSubmodule_2 l C) (IsogenyEstimates.submoduleInProof_71 l C) = aeval (IsogenyEstimates.V.submoduleZMod_4 l C) (IsogenyEstimates.g l C) /
      (IsogenyEstimates.valuationIdentity l C : RatFunc submoduleInProof) ^ 3 := by
    have hlinImpl : (algebraMap submoduleInProof (RatFunc submoduleInProof) (IsogenyEstimates.valuationIdentity l C : submoduleInProof)) * IsogenyEstimates.V.ratFuncSubmodule_2 l C -
        algebraMap submoduleInProof (RatFunc submoduleInProof) (IsogenyEstimates.arrIdentity l / 3) = IsogenyEstimates.V.submoduleZMod_4 l C := by
      rw [IsogenyEstimates.V.ratFuncSubmodule_2, map_natCast]; field_simp; ring
    rw [IsogenyEstimates.submoduleInProof_71, aeval_mul, aeval_comp, aeval_C]
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [hlinImpl]
    simp only [one_div, map_inv₀, map_pow, map_natCast]
    field_simp
  rw [hd, hgh, div_pow, mul_div_assoc', ← h2aImpl]
  field_simp

end IsogenyEstimates.V
