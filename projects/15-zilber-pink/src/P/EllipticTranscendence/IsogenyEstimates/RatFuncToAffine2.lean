import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

open Polynomial

noncomputable section

section AlgImpl

universe u

variable {submoduleInProof : Type u} [Field submoduleInProof]

theorem injectiveAlgebraMap_14 : Function.Injective (algebraMap submoduleInProof[X] (RatFunc submoduleInProof)) :=
  IsFractionRing.injective submoduleInProof[X] (RatFunc submoduleInProof)

theorem algebraMapNeZero_9 {q : submoduleInProof[X]} (hq : q ≠ 0) : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem algebraMapIdentity_195 (p q : submoduleInProof[X]) (hq : q ≠ 0) :
    p * (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q).denom =
      (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q).num * q := by
  set z := algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.num / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (algebraMapNeZero_9 hd) (algebraMapNeZero_9 hq)] at e
  apply injectiveAlgebraMap_14
  simp only [map_mul]
  linear_combination -e

theorem algebraMapIdentity_85 (p q : submoduleInProof[X]) (hq : q ≠ 0) :
    ratFuncSubmodule_3 (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q) =
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative p * q - p * derivative q) /
        algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q ^ 2 := by
  have h1 := algebraMapIdentity_195 p q hq
  set z := algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap submoduleInProof[X] (RatFunc submoduleInProof)) h1
  have H2 := congrArg (algebraMap submoduleInProof[X] (RatFunc submoduleInProof)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold ratFuncSubmodule_3
  rw [div_eq_div_iff (pow_ne_zero 2 (algebraMapNeZero_9 hd)) (pow_ne_zero 2 (algebraMapNeZero_9 hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q)) * H2 +
    (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative z.denom) * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q +
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative q) * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom) * H1

theorem ratFuncEqEval {L : Type u} [Field L] (φ : submoduleInProof →+* L) (a : L) (p q : submoduleInProof[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := algebraMapIdentity_195 p q hq0Impl
  set z := algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q with hz
  have e := congrArg (eval₂ φ a) h1
  simp only [eval₂_mul] at e
  have hden : z.denom.eval₂ φ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have hn : z.num.eval₂ φ a = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    have := congrArg (eval₂ φ a) huv
    simp [eval₂_mul, eval₂_add, h0, hn] at this
  unfold RatFunc.eval
  rw [div_eq_div_iff hden hq]
  linear_combination -e

def MatrixConditionZModCondition {L : Type u} [Field L] (φ : submoduleInProof →+* L) (a : L) (z : RatFunc submoduleInProof) (v w : L) : Prop :=
  ∃ p q : submoduleInProof[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem MatrixConditionZModCondition.ratFuncIdentity {L : Type u} [Field L] {φ : submoduleInProof →+* L} {a : L} {z : RatFunc submoduleInProof} {v w : L}
    (h : MatrixConditionZModCondition φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (ratFuncSubmodule_3 z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨ratFuncEqEval φ a p q hq, ?_⟩
  rw [algebraMapIdentity_85 p q hq0Impl, ← map_pow, ratFuncEqEval φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

theorem MatrixConditionZModCondition.add {L : Type u} [Field L] {φ : submoduleInProof →+* L} {a : L} {z1Impl z2Impl : RatFunc submoduleInProof} {v1 w1Impl v2 w2Impl : L}
    (h1 : MatrixConditionZModCondition φ a z1Impl v1 w1Impl) (h2 : MatrixConditionZModCondition φ a z2Impl v2 w2Impl) : MatrixConditionZModCondition φ a (z1Impl + z2Impl) (v1 + v2) (w1Impl + w2Impl) := by
  obtain ⟨p1, q1Impl, hq1Impl, rfl, rfl, rfl⟩ := h1
  obtain ⟨p2, q2Impl, hq2Impl, rfl, rfl, rfl⟩ := h2
  have hMapDivIdentity_2 : q1Impl ≠ 0 := by rintro rfl; simp at hq1Impl
  have hInlDistinct_2 : q2Impl ≠ 0 := by rintro rfl; simp at hq2Impl
  refine ⟨p1 * q2Impl + p2 * q1Impl, q1Impl * q2Impl, by rw [eval₂_mul]; exact mul_ne_zero hq1Impl hq2Impl, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ (algebraMapNeZero_9 hMapDivIdentity_2) (algebraMapNeZero_9 hInlDistinct_2)]
    simp only [map_add, map_mul]
    ring
  · simp only [eval₂_mul, eval₂_add]
    field_simp
  · simp only [derivative_mul, derivative_add, eval₂_mul, eval₂_add, eval₂_sub]
    field_simp
    ring

theorem MatrixConditionZModCondition.aevalIff {L : Type u} [Field L] (φ : submoduleInProof →+* L) (a : L) : MatrixConditionZModCondition φ a 0 0 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem MatrixConditionZModCondition.mprInProof {L : Type u} [Field L] {φ : submoduleInProof →+* L} {a : L} {ι : Type*} (s : Finset ι)
    (z : ι → RatFunc submoduleInProof) (v w : ι → L) (h : ∀ i ∈ s, MatrixConditionZModCondition φ a (z i) (v i) (w i)) :
    MatrixConditionZModCondition φ a (∑ i ∈ s, z i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MatrixConditionZModCondition.aevalIff φ a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end AlgImpl

end

end IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

namespace IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

open Polynomial

noncomputable section

section LogDeriv

universe u

variable {submoduleInProof : Type u} [Field submoduleInProof]

theorem ratFuncNeZero_2 (c : submoduleInProof) : (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c) ≠ 0 := by
  have : RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]; exact algebraMapNeZero_9 (X_sub_C_ne_zero c)

theorem polynomialNeAlgebraMap_2 (c : submoduleInProof) (E : submoduleInProof[X]) (S1 S2Impl : RatFunc submoduleInProof) (hE : E ≠ 0)
    (h1 : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative E) / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) E = S1)
    (h2 : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (derivative E) * E - derivative E ^ 2) /
        algebraMap submoduleInProof[X] (RatFunc submoduleInProof) E ^ 2 = -S2Impl) :
    (X - Polynomial.C c) * E ≠ 0 ∧
    algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative ((X - Polynomial.C c) * E)) /
        algebraMap submoduleInProof[X] (RatFunc submoduleInProof) ((X - Polynomial.C c) * E) =
      1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c) + S1 ∧
    algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (derivative ((X - Polynomial.C c) * E)) *
          ((X - Polynomial.C c) * E) - derivative ((X - Polynomial.C c) * E) ^ 2) /
        algebraMap submoduleInProof[X] (RatFunc submoduleInProof) ((X - Polynomial.C c) * E) ^ 2 =
      -(1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c) ^ 2 + S2Impl) := by
  have hu := ratFuncNeZero_2 c
  have hMulEqJ := algebraMapNeZero_9 hE
  have hxu : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (X - Polynomial.C c) =
      RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  refine ⟨mul_ne_zero (X_sub_C_ne_zero _) hE, ?_, ?_⟩
  · rw [← h1]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, hxu]
    field_simp
  · rw [neg_add, ← h2]
    simp only [derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, map_sub, map_pow, hxu]
    field_simp
    ring

theorem polynomialNeAlgebraMap {ι : Type*} (s : Finset ι) (c : ι → submoduleInProof) :
    (∏ i ∈ s, (X - Polynomial.C (c i))) ≠ 0 ∧
    algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) /
        algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (∏ i ∈ s, (X - Polynomial.C (c i))) =
      ∑ i ∈ s, 1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (c i)) ∧
    algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) *
          (∏ i ∈ s, (X - Polynomial.C (c i))) - derivative (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2) /
        algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2 =
      -∑ i ∈ s, 1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (c i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hE, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact polynomialNeAlgebraMap_2 (c i) _ _ _ hE h1 h2

end LogDeriv

end

end IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

namespace IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

open Polynomial

noncomputable section

section ratFunc_107

variable {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof]

theorem subsetToFinite (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    (toAffinePoint_12 l C).Finite :=
  (Set.toFinite (C : Set (weierstrassCurveSubmodule l).toAffine.Point)).sdiff

theorem valuationIdentityEqToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    valuationIdentity l C = (subsetToFinite l C).toFinset.card + 1 := by
  unfold valuationIdentity
  rw [← Set.ncard_eq_toFinset_card _ (subsetToFinite l C),
    Set.ncard_sdiff_singleton_add_one C.zero_mem (Set.toFinite _)]
  exact Nat.card_coe_set_eq _

theorem algebraMapEqRatFunc_2 (l : submoduleInProof) : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) =
    RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) l) := by
  simp [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem algebraMapEqRatFunc_5 (l : submoduleInProof) : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (f l)) =
    3 * RatFunc.X ^ 2 - 2 * (1 + algebraMap submoduleInProof (RatFunc submoduleInProof) l) * RatFunc.X +
      algebraMap submoduleInProof (RatFunc submoduleInProof) l := by
  simp [f, derivative_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem evalEqMul_3 (l c : submoduleInProof) : (f l).eval c = c * (c - 1) * (c - l) := by simp [f]

theorem derivativeEqPow (l c : submoduleInProof) : (derivative (f l)).eval c = 3 * c ^ 2 - 2 * (1 + l) * c + l := by
  simp [f, derivative_mul]; ring

theorem algebraMapEqRatFunc_3 (l c : submoduleInProof) :
    algebraMap submoduleInProof (RatFunc submoduleInProof) ((derivative (f l)).eval c) /
        (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c) +
      2 * algebraMap submoduleInProof (RatFunc submoduleInProof) ((f l).eval c) /
        (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c) ^ 2 =
    RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c -
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (f l)) *
        (1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c)) +
      2 * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) *
        (1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c) ^ 2) := by
  have hu := ratFuncNeZero_2 c
  rw [algebraMapEqRatFunc_2, algebraMapEqRatFunc_5, evalEqMul_3, derivativeEqPow]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  field_simp
  ring

end ratFunc_107

end

end IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

namespace IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

open Polynomial

noncomputable section

theorem valuationIdentityNeZero_4 {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] : (valuationIdentity l C : RatFunc submoduleInProof) ≠ 0 := by
  rw [← map_natCast (algebraMap submoduleInProof (RatFunc submoduleInProof))]
  refine (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ?_)
  rw [valuationIdentityEqToFinset l C]; exact Nat.succ_ne_zero _

end

end IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

namespace IsogenyEstimates.V

open Polynomial IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

theorem submoduleToFinset_2 : SubmoduleCharZeroCondition_16 := by
  intro submoduleInProof _ _ _ l C _
  have hfin := subsetToFinite l C
  have hn := valuationIdentityNeZero_4 l C
  obtain ⟨hD, hD1, hD2Impl⟩ := polynomialNeAlgebraMap hfin.toFinset (fun T => pointSubmodule T)
  have hDn : MvPolynomialIsHomogeneousCondition_2 l C = ∏ T ∈ hfin.toFinset, (X - Polynomial.C (pointSubmodule T)) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  have hValuationIdentityIdentity_2 : submoduleRatFunc l C = (1 / (valuationIdentity l C : RatFunc submoduleInProof)) *
      ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) := by
    rw [← hD1, submoduleRatFunc, hDn]
    field_simp
  have hValuationIdentityIdentity_42 : ratFuncSubmodule_3 (submoduleRatFunc l C) = (1 / (valuationIdentity l C : RatFunc submoduleInProof)) *
      -∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) ^ 2 := by
    rw [← hD2Impl]
    have e : submoduleRatFunc l C = algebraMap submoduleInProof[X] (RatFunc submoduleInProof)
        (Polynomial.C (1 / (valuationIdentity l C : submoduleInProof)) * derivative (∏ T ∈ hfin.toFinset, (X - Polynomial.C (pointSubmodule T)))) /
        algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (∏ T ∈ hfin.toFinset, (X - Polynomial.C (pointSubmodule T))) := by
      rw [submoduleRatFunc, hDn, map_mul, RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
      field_simp
    rw [e, algebraMapIdentity_85 _ _ hD]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub, map_pow,
      RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
    field_simp
  have hsum : ∑ᶠ T ∈ toAffinePoint_12 l C,
      (algebraMap submoduleInProof (RatFunc submoduleInProof) ((derivative (f l)).eval (pointSubmodule T)) /
          (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) +
        2 * algebraMap submoduleInProof (RatFunc submoduleInProof) ((f l).eval (pointSubmodule T)) /
          (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) ^ 2) =
      (hfin.toFinset.card : RatFunc submoduleInProof) * RatFunc.X -
        algebraMap submoduleInProof (RatFunc submoduleInProof) (∑ T ∈ hfin.toFinset, pointSubmodule T) -
        algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (f l)) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) +
        2 * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [algebraMapEqRatFunc_3, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, map_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hsx : mvPolynomialBound_2 l C = ∑ T ∈ hfin.toFinset, pointSubmodule T := finsum_mem_eq_finite_toFinset_sum _ hfin
  unfold ratFuncSubmodule_2 submoduleZMod_4 M p
  rw [hsum, hValuationIdentityIdentity_42, hValuationIdentityIdentity_2, hsx]
  have hcard : (valuationIdentity l C : RatFunc submoduleInProof) = (hfin.toFinset.card : RatFunc submoduleInProof) + 1 := by
    rw [valuationIdentityEqToFinset l C]; push_cast; ring
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) = A
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) ^ 2 = B
  simp only [map_div₀, map_sub, map_natCast]
  rw [hcard] at hn ⊢
  field_simp
  ring

end IsogenyEstimates.V

namespace IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

section ratFunc_103

variable {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof] {L : Type} [Field L] [Algebra submoduleInProof L] [DecidableEq L]

theorem powEqArrIdentity (l : submoduleInProof) {x y : submoduleInProof} (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + arrIdentity l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [weierstrassCurveSubmodule] at e
  linear_combination e

theorem powEqAlgebraMap_13 (l : submoduleInProof) {x y : L} (h : ((weierstrassCurveSubmodule l).toAffine⁄L).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap submoduleInProof L (arrIdentity l) * x ^ 2 + algebraMap submoduleInProof L l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [weierstrassCurveSubmodule] at e
  linear_combination e

theorem pointSubmoduleDistinct_3 (l : submoduleInProof) (S : ((weierstrassCurveSubmodule l).toAffine⁄L).Point) (T : (weierstrassCurveSubmodule l).toAffine.Point)
    (hS0 : S ≠ 0) (hT0Impl : T ≠ 0) (h1 : S ≠ toAffinePoint l L T) (h2 : S ≠ toAffinePoint l L (-T)) :
    pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T) ≠ 0 ∧
    pointSubmodule (S + toAffinePoint l L T) + pointSubmodule (S + toAffinePoint l L (-T)) =
      2 * algebraMap submoduleInProof L (pointSubmodule T) +
        2 * algebraMap submoduleInProof L ((derivative (f l)).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) +
        4 * algebraMap submoduleInProof L ((f l).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 2 ∧
    pointSubmodule_2 (S + toAffinePoint l L T) + pointSubmodule_2 (S + toAffinePoint l L (-T)) =
      2 * pointSubmodule_2 S * (-(algebraMap submoduleInProof L ((derivative (f l)).eval (pointSubmodule T)) /
          (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 2) -
        4 * algebraMap submoduleInProof L ((f l).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 3) := by
  rcases S with _ | ⟨RowSubmoduleCondition, derivationGtGt_2, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨sqrtInProof_3, sqrtInProof_4, hT⟩
  · exact absurd rfl hT0Impl
  obtain ⟨hT', hbc⟩ : ∃ h', toAffinePoint l L (.some sqrtInProof_3 sqrtInProof_4 hT) =
      .some (W' := (weierstrassCurveSubmodule l).toAffine⁄L) (algebraMap submoduleInProof L sqrtInProof_3) (algebraMap submoduleInProof L sqrtInProof_4) h' := ⟨_, rfl⟩
  have hx : RowSubmoduleCondition ≠ algebraMap submoduleInProof L sqrtInProof_3 := by
    intro hx
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT')).mp hx with h | h
    · exact h1 (h.trans hbc.symm)
    · exact h2 (by rw [map_neg, hbc]; exact h)
  have hs : RowSubmoduleCondition - algebraMap submoduleInProof L sqrtInProof_3 ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨hT'', hHTSqrt⟩ : ∃ h', toAffinePoint l L (-(.some sqrtInProof_3 sqrtInProof_4 hT)) =
      .some (W' := (weierstrassCurveSubmodule l).toAffine⁄L) (algebraMap submoduleInProof L sqrtInProof_3)
        (algebraMap submoduleInProof L ((weierstrassCurveSubmodule l).toAffine.negY sqrtInProof_3 sqrtInProof_4)) h' := ⟨_, rfl⟩
  rw [hbc, hHTSqrt, Point.add_some (fun h => hx h.1), Point.add_some (fun h => hx h.1)]
  have eSImpl := powEqAlgebraMap_13 l hS
  have eT := congrArg (algebraMap submoduleInProof L) (powEqArrIdentity l hT)
  simp only [map_add, map_mul, map_pow] at eT
  have hneg : algebraMap submoduleInProof L ((weierstrassCurveSubmodule l).toAffine.negY sqrtInProof_3 sqrtInProof_4) = -algebraMap submoduleInProof L sqrtInProof_4 := by simp [weierstrassCurveSubmodule]
  simp only [pointSubmodule, pointSubmodule_2, addY, negAddY, addX, negY, slope_of_X_ne hx, hneg, evalEqMul_3, derivativeEqPow]
  simp only [weierstrassCurveSubmodule, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.baseChange, map_zero, zero_mul, add_zero, sub_zero, neg_sub, neg_zero]
  have hA : algebraMap submoduleInProof L (arrIdentity l) = -(1 + algebraMap submoduleInProof L l) := by simp [arrIdentity]
  rw [hA] at eSImpl eT
  simp only [hA, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  refine ⟨hs, ?_, ?_⟩
  · field_simp
    linear_combination 2 * eSImpl + 2 * eT
  · field_simp
    linear_combination (-2 * derivationGtGt_2) * eSImpl + (-6 * derivationGtGt_2) * eT

end ratFunc_103

end

end IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

namespace IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

section FrameRangeBoundCondition

variable {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof]

theorem ratFuncSubmodule_6 {L : Type} [Field L] (φ : submoduleInProof →+* L) (a : L) :
    MatrixConditionZModCondition φ a (RatFunc.X : RatFunc submoduleInProof) a 1 :=
  ⟨X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp, by simp⟩

theorem algebraMapSubmodule {L : Type} [Field L] (φ : submoduleInProof →+* L) (a : L) (c d e : submoduleInProof) (h : a - φ c ≠ 0) :
    MatrixConditionZModCondition φ a
      (algebraMap submoduleInProof (RatFunc submoduleInProof) d / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c) +
        2 * algebraMap submoduleInProof (RatFunc submoduleInProof) e / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c) ^ 2)
      (φ d / (a - φ c) + 2 * φ e / (a - φ c) ^ 2)
      (-(φ d / (a - φ c) ^ 2) - 4 * φ e / (a - φ c) ^ 3) := by
  have hu := ratFuncNeZero_2 c
  refine ⟨Polynomial.C d * (X - Polynomial.C c) + Polynomial.C e + Polynomial.C e,
    (X - Polynomial.C c) ^ 2, by rw [eval₂_pow]; simpa using pow_ne_zero 2 h, ?_, ?_, ?_⟩
  · have e1 : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (X - Polynomial.C c) =
        RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) c := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have e2 : ∀ t : submoduleInProof, algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (Polynomial.C t) = algebraMap submoduleInProof (RatFunc submoduleInProof) t := by
      intro t; simp [RatFunc.algebraMap_C]
    simp only [map_add, map_mul, map_pow, e1, e2]
    field_simp
    ring
  · simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    field_simp
    ring
  · simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_C, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one,
      eval₂_zero, eval₂_natCast, zero_mul, zero_add, add_zero, sub_zero, mul_one, map_ofNat, map_natCast, Nat.cast_ofNat, eval₂_ofNat]
    field_simp
    ring

theorem toFinsetIff (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (T : (weierstrassCurveSubmodule l).toAffine.Point) : T ∈ (subsetToFinite l C).toFinset ↔ T ∈ C ∧ T ≠ 0 := by
  simp [toAffinePoint_12]

theorem toFinsetIdentity_5 {M : Type*} [AddCommMonoid M] (l : submoduleInProof)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (g : (weierstrassCurveSubmodule l).toAffine.Point → M) :
    ∑ T ∈ (subsetToFinite l C).toFinset, g (-T) = ∑ T ∈ (subsetToFinite l C).toFinset, g T := by
  apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
  · intro T hT
    rw [toFinsetIff] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T hT
    rw [toFinsetIff] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T _; simp
  · intro T _; simp
  · intro T _; rfl

theorem pointSubmoduleIdentity (l : submoduleInProof) (T : (weierstrassCurveSubmodule l).toAffine.Point) : pointSubmodule (-T) = pointSubmodule T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem toAffineEqInsert (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) :
    (C : Set (weierstrassCurveSubmodule l).toAffine.Point) = insert 0 (toAffinePoint_12 l C) := by
  rw [toAffinePoint_12, Set.insert_sdiff_singleton, Set.insert_eq_of_mem C.zero_mem]

theorem toAffineEqToFinset {M : Type*} [AddCommMonoid M] (l : submoduleInProof)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (g : (weierstrassCurveSubmodule l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), g T =
      g 0 + ∑ T ∈ (subsetToFinite l C).toFinset, g T := by
  rw [toAffineEqInsert, finsum_mem_insert _ (by simp [toAffinePoint_12]) (subsetToFinite l C),
    finsum_mem_eq_finite_toFinset_sum _ (subsetToFinite l C)]

theorem toAffineIdentity_13 {M : Type*} [AddCommMonoid M] (l : submoduleInProof)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) (U : (weierstrassCurveSubmodule l).toAffine.Point) (hU : U ∈ C)
    (g : (weierstrassCurveSubmodule l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), g (U + T) =
      ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), g T := by
  apply finsum_mem_eq_of_bijOn (fun T => U + T)
  · refine ⟨fun T hT => C.add_mem hU hT, fun T _ T' _ h => add_left_cancel h, fun T hT => ?_⟩
    exact ⟨-U + T, C.add_mem (C.neg_mem hU) hT, by simp⟩
  · intro T _; rfl

variable [CharZero submoduleInProof] {L : Type} [Field L] [Algebra submoduleInProof L] [DecidableEq L]

omit [DecidableEq L] in
theorem valueNeZero_459 (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [Algebra submoduleInProof L] : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap submoduleInProof L) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem algebraMapMemToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (a : L)
    (h : ∀ T ∈ (subsetToFinite l C).toFinset, a - algebraMap submoduleInProof L (pointSubmodule T) ≠ 0) :
    MatrixConditionZModCondition (algebraMap submoduleInProof L) a (submoduleZMod_4 l C)
      (a + ∑ T ∈ (subsetToFinite l C).toFinset,
        (algebraMap submoduleInProof L ((derivative (f l)).eval (pointSubmodule T)) / (a - algebraMap submoduleInProof L (pointSubmodule T)) +
          2 * algebraMap submoduleInProof L ((f l).eval (pointSubmodule T)) / (a - algebraMap submoduleInProof L (pointSubmodule T)) ^ 2))
      (1 + ∑ T ∈ (subsetToFinite l C).toFinset,
        (-(algebraMap submoduleInProof L ((derivative (f l)).eval (pointSubmodule T)) / (a - algebraMap submoduleInProof L (pointSubmodule T)) ^ 2) -
          4 * algebraMap submoduleInProof L ((f l).eval (pointSubmodule T)) / (a - algebraMap submoduleInProof L (pointSubmodule T)) ^ 3)) := by
  unfold submoduleZMod_4
  rw [finsum_mem_eq_finite_toFinset_sum _ (subsetToFinite l C)]
  exact (ratFuncSubmodule_6 _ a).add (MatrixConditionZModCondition.mprInProof _ _ _ _ fun T hT => algebraMapSubmodule _ a _ _ _ (h T hT))

theorem sNeToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (S : ((weierstrassCurveSubmodule l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ toAffinePoint l L T) :
    S ≠ 0 ∧ ∀ T ∈ (subsetToFinite l C).toFinset,
      pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T) ≠ 0 ∧
      pointSubmodule (S + toAffinePoint l L T) + pointSubmodule (S + toAffinePoint l L (-T)) =
        2 * algebraMap submoduleInProof L (pointSubmodule T) +
          2 * algebraMap submoduleInProof L ((derivative (f l)).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) +
          4 * algebraMap submoduleInProof L ((f l).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 2 ∧
      pointSubmodule_2 (S + toAffinePoint l L T) + pointSubmodule_2 (S + toAffinePoint l L (-T)) =
        2 * pointSubmodule_2 S * (-(algebraMap submoduleInProof L ((derivative (f l)).eval (pointSubmodule T)) /
            (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 2) -
          4 * algebraMap submoduleInProof L ((f l).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 3) := by
  have hS0 : S ≠ 0 := by simpa using hSC 0 C.zero_mem
  refine ⟨hS0, fun T hT => ?_⟩
  rw [toFinsetIff] at hT
  exact pointSubmoduleDistinct_3 l S T hS0 hT.2 (hSC T hT.1) (hSC (-T) (C.neg_mem hT.1))

end FrameRangeBoundCondition

end

end IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

namespace IsogenyEstimates.V

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

theorem submoduleKey_2 : SubmoduleCharZeroCondition_22 := by
  intro submoduleInProof _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := sNeToFinset l C S hSC
  have hrep := algebraMapMemToFinset l C (pointSubmodule S) (fun T hT => (key T hT).1)
  rw [hrep.ratFuncIdentity.1, finsum_mem_eq_finite_toFinset_sum _ (subsetToFinite l C)]
  congr 1
  have hr := toFinsetIdentity_5 l C (fun T => pointSubmodule (S + toAffinePoint l L T) - algebraMap submoduleInProof L (pointSubmodule T))
  simp only [pointSubmoduleIdentity] at hr
  have h2 : (2 : L) * ∑ T ∈ (subsetToFinite l C).toFinset,
        (pointSubmodule (S + toAffinePoint l L T) - algebraMap submoduleInProof L (pointSubmodule T)) =
      2 * ∑ T ∈ (subsetToFinite l C).toFinset,
        (algebraMap submoduleInProof L ((derivative (f l)).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) +
          2 * algebraMap submoduleInProof L ((f l).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, hx, -⟩ := key T hT
    linear_combination hx
  exact (mul_left_cancel₀ (valueNeZero_459 submoduleInProof) h2).symm

theorem submoduleKey : SubmoduleCharZeroCondition_23 := by
  intro submoduleInProof _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := sNeToFinset l C S hSC
  have hrep := algebraMapMemToFinset l C (pointSubmodule S) (fun T hT => (key T hT).1)
  rw [hrep.ratFuncIdentity.2, toAffineEqToFinset l C (fun T => pointSubmodule_2 (S + toAffinePoint l L T))]
  simp only [map_zero, add_zero]
  rw [mul_add, mul_one]
  congr 1
  have hr := toFinsetIdentity_5 l C (fun T => pointSubmodule_2 (S + toAffinePoint l L T))
  have h2 : (2 : L) * ∑ T ∈ (subsetToFinite l C).toFinset, pointSubmodule_2 (S + toAffinePoint l L T) =
      2 * (pointSubmodule_2 S * ∑ T ∈ (subsetToFinite l C).toFinset,
        (-(algebraMap submoduleInProof L ((derivative (f l)).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 2) -
          4 * algebraMap submoduleInProof L ((f l).eval (pointSubmodule T)) / (pointSubmodule S - algebraMap submoduleInProof L (pointSubmodule T)) ^ 3)) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, -, hy⟩ := key T hT
    linear_combination hy
  exact (mul_left_cancel₀ (valueNeZero_459 submoduleInProof) h2).symm

end IsogenyEstimates.V

namespace IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] {L : Type} [Field L] [Algebra submoduleInProof L]
  [DecidableEq L]

theorem addDistinct_14 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)
    (S : ((weierstrassCurveSubmodule l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ toAffinePoint l L T) (U : (weierstrassCurveSubmodule l).toAffine.Point)
    (hU : U ∈ C) : ∀ T ∈ C, S + toAffinePoint l L U ≠ toAffinePoint l L T := by
  intro T hT h
  apply hSC (T - U) (C.sub_mem hT hU)
  rw [map_sub, ← h, add_sub_cancel_right]

theorem ratFuncEqToAffine (l : submoduleInProof) (h0 : l ≠ 0) (h1 : l ≠ 1)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (S : ((weierstrassCurveSubmodule l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ toAffinePoint l L T) :
    RatFunc.eval (algebraMap submoduleInProof L) (pointSubmodule S) (submoduleZMod_4 l C) =
      ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), pointSubmodule (S + toAffinePoint l L T) -
        ∑ T ∈ (subsetToFinite l C).toFinset, algebraMap submoduleInProof L (pointSubmodule T) := by
  rw [IsogenyEstimates.V.submoduleKey_2 submoduleInProof l h0 h1 C L S hSC, toAffineEqToFinset l C (fun T => pointSubmodule (S + toAffinePoint l L T)),
    finsum_mem_eq_finite_toFinset_sum _ (subsetToFinite l C), Finset.sum_sub_distrib]
  simp only [map_zero, add_zero]
  ring

end

end IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

namespace IsogenyEstimates.V

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

theorem submoduleAddDistinct : SubmoduleCharZeroCondition_9 := by
  intro submoduleInProof _ _ _ l h0 h1 C _ L _ _ _ S hSC U hU
  have hAddDistinctIdentity := addDistinct_14 l C S hSC U hU
  have htrImpl : ∀ {M : Type} [AddCommMonoid M] (g : ((weierstrassCurveSubmodule l).toAffine⁄L).Point → M),
      ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), g (S + toAffinePoint l L U + toAffinePoint l L T) =
        ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), g (S + toAffinePoint l L T) := by
    intro M _ g
    have := toAffineIdentity_13 l C U hU (fun T => g (S + toAffinePoint l L T))
    simp only [map_add, ← add_assoc] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [ratFuncEqToAffine l h0 h1 C _ hAddDistinctIdentity, ratFuncEqToAffine l h0 h1 C _ hSC,
      htrImpl (fun P => pointSubmodule P)]
  · rw [submoduleKey submoduleInProof l h0 h1 C L _ hAddDistinctIdentity, submoduleKey submoduleInProof l h0 h1 C L _ hSC, htrImpl (fun P => pointSubmodule_2 P)]

end IsogenyEstimates.V
