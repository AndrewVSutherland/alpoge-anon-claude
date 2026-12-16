import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine2
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleAddValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.C.MaxSynthPendingDepthAddLeftCancelTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof]

def inrLeCard (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (T : (weierstrassCurveSubmodule l).toAffine.Point) :
    submoduleInProof[X] :=
  ∏ T' ∈ (subsetToFinite l C).toFinset.erase T, (X - Polynomial.C (pointSubmodule T'))

def hasDerivAtGtEval (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (T : (weierstrassCurveSubmodule l).toAffine.Point) :
    submoduleInProof[X] :=
  ∏ T' ∈ ((subsetToFinite l C).toFinset.erase T).erase (-T), (X - Polynomial.C (pointSubmodule T'))

def morGt (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (a : submoduleInProof) : submoduleInProof :=
  a + ∑ T ∈ (subsetToFinite l C).toFinset,
    ((derivative (f l)).eval (pointSubmodule T) / (a - pointSubmodule T) + 2 * (f l).eval (pointSubmodule T) / (a - pointSubmodule T) ^ 2)

def submatrixIdentity_2 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (a : submoduleInProof) : submoduleInProof :=
  1 + ∑ T ∈ (subsetToFinite l C).toFinset,
    (-((derivative (f l)).eval (pointSubmodule T) / (a - pointSubmodule T) ^ 2) - 4 * (f l).eval (pointSubmodule T) / (a - pointSubmodule T) ^ 3)

def existsIsUnitFactorial_2 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] : submoduleInProof[X] :=
  (X - Polynomial.C (morGt l C 0)) * MvPolynomialIsHomogeneousCondition_2 l C +
    ∑ T ∈ (subsetToFinite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (pointSubmodule T)) * inrLeCard l C T +
        Polynomial.C (2 * (f l).eval (pointSubmodule T)) * hasDerivAtGtEval l C T)

theorem evalEqZero_168 (l : submoduleInProof) (T : (weierstrassCurveSubmodule l).toAffine.Point) (h : -T = T) : (f l).eval (pointSubmodule T) = 0 := by
  rcases T with _ | ⟨x, y, hxy⟩
  · simp [pointSubmodule, evalEqMul_3]
  · rw [Point.neg_some, Point.some.injEq, XEqIffSlopeOfYNeTheory.toAffineIdentity_14] at h
    have hy : y = 0 := by linear_combination -h.2 / 2
    have he := XEqIffSlopeOfYNeTheory.existsMvPolynomialAeval_2 l hxy
    rw [hy] at he
    simp only [pointSubmodule, evalEqMul_3, arrIdentity] at he ⊢
    linear_combination -he

theorem polynomialIdentity_109 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT : T ∈ (subsetToFinite l C).toFinset) :
    (X - Polynomial.C (pointSubmodule T)) * inrLeCard l C T = MvPolynomialIsHomogeneousCondition_2 l C := by
  rw [inrLeCard, Finset.mul_prod_erase _ (fun T' => X - Polynomial.C (pointSubmodule T')) hT, MaxSynthPendingDepthAddLeftCancelTheory.toFinsetIdentity_2]

theorem polynomialIdentity_217 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT : T ∈ (subsetToFinite l C).toFinset) (hn : -T ≠ T) :
    (X - Polynomial.C (pointSubmodule T)) ^ 2 * hasDerivAtGtEval l C T = MvPolynomialIsHomogeneousCondition_2 l C := by
  have hm : -T ∈ (subsetToFinite l C).toFinset.erase T := by
    rw [Finset.mem_erase]
    refine ⟨hn, ?_⟩
    rw [toFinsetIff] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  have e := Finset.mul_prod_erase _ (fun T' => (X - Polynomial.C (pointSubmodule T'))) hm
  rw [← polynomialIdentity_109 l C T hT, inrLeCard, ← e, hasDerivAtGtEval, pointSubmoduleIdentity]
  ring

theorem addEqPow_39 (D D' u p1 q1Impl p2 q2Impl d e : submoduleInProof) (hu : u ≠ 0) (h1 : u * p1 = D) (h2 : p1 + u * q1Impl = D')
    (ltTransPolynomialIdentityLt : (u ^ 2 * p2 = D ∧ 2 * u * p2 + u ^ 2 * q2Impl = D') ∨ e = 0) :
    d * p1 + 2 * e * p2 = D * (d / u + 2 * e / u ^ 2) ∧
      d * q1Impl + 2 * e * q2Impl = D' * (d / u + 2 * e / u ^ 2) + D * (-(d / u ^ 2) - 4 * e / u ^ 3) := by
  subst h1 h2
  have hq1Impl : q1Impl * u = u * q1Impl := by ring
  rcases ltTransPolynomialIdentityLt with ⟨h3, h4⟩ | rfl
  · have hp2 : p2 * u = p1 := by
      apply mul_left_cancel₀ hu
      linear_combination h3
    have hq2Impl : q2Impl * u ^ 2 = u * q1Impl - p1 := by linear_combination h4 - 2 * hp2
    have epsilonMulVecMulVec : p2 = p1 / u := by rw [eq_div_iff hu]; exact hp2
    have toFunInvFun_2 : q2Impl = (u * q1Impl - p1) / u ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hu)]; exact hq2Impl
    rw [epsilonMulVecMulVec, toFunInvFun_2]
    constructor <;> (field_simp; try ring)
  · constructor <;> (field_simp; try ring)

theorem monicEqToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    (MvPolynomialIsHomogeneousCondition_2 l C).Monic ∧ (MvPolynomialIsHomogeneousCondition_2 l C).natDegree = (subsetToFinite l C).toFinset.card := by
  rw [MaxSynthPendingDepthAddLeftCancelTheory.toFinsetIdentity_2]
  refine ⟨monic_prod_of_monic _ _ fun T _ => monic_X_sub_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
  simp

theorem natDegreeLeToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (T : (weierstrassCurveSubmodule l).toAffine.Point) :
    (inrLeCard l C T).natDegree ≤ (subsetToFinite l C).toFinset.card ∧
      (hasDerivAtGtEval l C T).natDegree ≤ (subsetToFinite l C).toFinset.card := by
  constructor
  · rw [inrLeCard, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [hasDerivAtGtEval, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_erase_le).trans Finset.card_erase_le

theorem monicEqToFinset_2 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    (existsIsUnitFactorial_2 l C).Monic ∧ (existsIsUnitFactorial_2 l C).natDegree = (subsetToFinite l C).toFinset.card + 1 := by
  obtain ⟨hm, hd⟩ := monicEqToFinset l C
  have hlead : ((X - Polynomial.C (morGt l C 0)) * MvPolynomialIsHomogeneousCondition_2 l C).Monic := (monic_X_sub_C _).mul hm
  have hLdNonneg : ((X - Polynomial.C (morGt l C 0)) * MvPolynomialIsHomogeneousCondition_2 l C).natDegree =
      (subsetToFinite l C).toFinset.card + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hm, natDegree_X_sub_C, hd, add_comm]
  have hs : (∑ T ∈ (subsetToFinite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (pointSubmodule T)) * inrLeCard l C T +
        Polynomial.C (2 * (f l).eval (pointSubmodule T)) * hasDerivAtGtEval l C T)).natDegree ≤
        (subsetToFinite l C).toFinset.card := by
    apply natDegree_sum_le_of_forall_le
    intro T _
    obtain ⟨h1, h2⟩ := natDegreeLeToFinset l C T
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1)
      ((natDegree_C_mul_le _ _).trans h2)
  have hlt : (∑ T ∈ (subsetToFinite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (pointSubmodule T)) * inrLeCard l C T +
        Polynomial.C (2 * (f l).eval (pointSubmodule T)) * hasDerivAtGtEval l C T)).degree <
        ((X - Polynomial.C (morGt l C 0)) * MvPolynomialIsHomogeneousCondition_2 l C).degree := by
    apply degree_lt_degree
    rw [hLdNonneg]; omega
  refine ⟨hlead.add_of_left hlt, ?_⟩
  rw [existsIsUnitFactorial_2, natDegree_add_eq_left_of_degree_lt hlt, hLdNonneg]

theorem evalEqToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (a : submoduleInProof) :
    (MvPolynomialIsHomogeneousCondition_2 l C).eval a = ∏ T ∈ (subsetToFinite l C).toFinset, (a - pointSubmodule T) := by
  rw [MaxSynthPendingDepthAddLeftCancelTheory.toFinsetIdentity_2, eval_prod]
  simp

theorem polynomialEqEval_21 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (a : submoduleInProof)
    (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT : T ∈ (subsetToFinite l C).toFinset) (hu : a - pointSubmodule T ≠ 0) :
    (Polynomial.C ((derivative (f l)).eval (pointSubmodule T)) * inrLeCard l C T +
        Polynomial.C (2 * (f l).eval (pointSubmodule T)) * hasDerivAtGtEval l C T).eval a =
      (MvPolynomialIsHomogeneousCondition_2 l C).eval a * ((derivative (f l)).eval (pointSubmodule T) / (a - pointSubmodule T) +
        2 * (f l).eval (pointSubmodule T) / (a - pointSubmodule T) ^ 2) ∧
    (derivative (Polynomial.C ((derivative (f l)).eval (pointSubmodule T)) * inrLeCard l C T +
        Polynomial.C (2 * (f l).eval (pointSubmodule T)) * hasDerivAtGtEval l C T)).eval a =
      (derivative (MvPolynomialIsHomogeneousCondition_2 l C)).eval a * ((derivative (f l)).eval (pointSubmodule T) / (a - pointSubmodule T) +
        2 * (f l).eval (pointSubmodule T) / (a - pointSubmodule T) ^ 2) +
      (MvPolynomialIsHomogeneousCondition_2 l C).eval a * (-((derivative (f l)).eval (pointSubmodule T) / (a - pointSubmodule T) ^ 2) -
        4 * (f l).eval (pointSubmodule T) / (a - pointSubmodule T) ^ 3) := by
  have e1 := polynomialIdentity_109 l C T hT
  have h1 := congrArg (eval a) e1
  have h2 := congrArg (fun p => (derivative p).eval a) e1
  simp only [eval_mul, eval_sub, eval_X, eval_C, derivative_mul, derivative_sub, derivative_X,
    derivative_C, eval_add, sub_zero, one_mul] at h1 h2
  have ltTransPolynomialIdentityLt : ((a - pointSubmodule T) ^ 2 * (hasDerivAtGtEval l C T).eval a = (MvPolynomialIsHomogeneousCondition_2 l C).eval a ∧
      2 * (a - pointSubmodule T) * (hasDerivAtGtEval l C T).eval a + (a - pointSubmodule T) ^ 2 * (derivative (hasDerivAtGtEval l C T)).eval a =
        (derivative (MvPolynomialIsHomogeneousCondition_2 l C)).eval a) ∨ (f l).eval (pointSubmodule T) = 0 := by
    by_cases hn : -T = T
    · exact Or.inr (evalEqZero_168 l T hn)
    · left
      have e2 := polynomialIdentity_217 l C T hT hn
      have h3 := congrArg (eval a) e2
      have h4 := congrArg (fun p => (derivative p).eval a) e2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_one,
        Nat.cast_ofNat] at h4
      refine ⟨h3, ?_⟩
      linear_combination h4
  obtain ⟨r1, r2⟩ := addEqPow_39 _ _ _ _ _ _ _ ((derivative (f l)).eval (pointSubmodule T)) ((f l).eval (pointSubmodule T)) hu
    h1 h2 ltTransPolynomialIdentityLt
  refine ⟨?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C]
    linear_combination r1
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C]
    linear_combination r2

theorem evalIdentity_336 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (a : submoduleInProof)
    (ha : ∀ T ∈ (subsetToFinite l C).toFinset, a - pointSubmodule T ≠ 0) :
    (existsIsUnitFactorial_2 l C).eval a = (MvPolynomialIsHomogeneousCondition_2 l C).eval a * (morGt l C a - morGt l C 0) ∧
      (derivative (existsIsUnitFactorial_2 l C)).eval a =
        (derivative (MvPolynomialIsHomogeneousCondition_2 l C)).eval a * (morGt l C a - morGt l C 0) + (MvPolynomialIsHomogeneousCondition_2 l C).eval a * submatrixIdentity_2 l C a := by
  have key := fun T hT => polynomialEqEval_21 l C a T hT (ha T hT)
  constructor
  · rw [existsIsUnitFactorial_2, eval_add, eval_finsetSum, Finset.sum_congr rfl (fun T hT => (key T hT).1),
      ← Finset.mul_sum]
    simp only [eval_mul, eval_sub, eval_X, eval_C, morGt]
    ring
  · rw [existsIsUnitFactorial_2, derivative_add, derivative_sum, eval_add, eval_finsetSum,
      Finset.sum_congr rfl (fun T hT => (key T hT).2), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, morGt, submatrixIdentity_2, sub_zero, one_mul]
    ring

theorem unfoldPointEq (l : submoduleInProof) (hl : l ≠ 0) : -toAffinePoint_6 l hl = toAffinePoint_6 l hl := by
  rw [toAffinePoint_6, Point.neg_some, Point.some.injEq, XEqIffSlopeOfYNeTheory.toAffineIdentity_14]
  simp

theorem pointSubmoduleIdentity_16 (l : submoduleInProof) (P : (weierstrassCurveSubmodule l).toAffine.Point) : V.pointSubmodule_2 (-P) = -V.pointSubmodule_2 P := by
  rcases P with _ | ⟨x, y, h⟩
  · show V.pointSubmodule_2 (-(0 : (weierstrassCurveSubmodule l).toAffine.Point)) = -V.pointSubmodule_2 (0 : (weierstrassCurveSubmodule l).toAffine.Point)
    rw [neg_zero]
    show (0 : submoduleInProof) = -0
    simp
  · rw [Point.neg_some]
    simp [V.pointSubmodule_2, weierstrassCurveSubmodule]

theorem pIdentity_63 (l : submoduleInProof) (P : (weierstrassCurveSubmodule l).toAffine.Point) (h : V.pointSubmodule_2 P = 0) : -P = P := by
  rcases P with _ | ⟨x, y, hh⟩
  · rfl
  · simp only [V.pointSubmodule_2] at h
    subst h
    rw [Point.neg_some, Point.some.injEq, XEqIffSlopeOfYNeTheory.toAffineIdentity_14]
    simp

theorem pIdentity_58 (l : submoduleInProof) (P Q : (weierstrassCurveSubmodule l).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : pointSubmodule P = pointSubmodule Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x1, y1Impl, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x2Impl, y2, h2⟩
  · exact absurd rfl hQ
  simp only [pointSubmodule] at h
  subst h
  rcases Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | rfl
  · left; rfl
  · right; rw [Point.neg_some]

theorem pointSubmoduleEqAlgebraMap (l : submoduleInProof) (P : (weierstrassCurveSubmodule l).toAffine.Point) : pointSubmodule (V.toAffinePoint l submoduleInProof P) = pointSubmodule P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem pointSubmoduleIdentity_17 (l : submoduleInProof) (P : (weierstrassCurveSubmodule l).toAffine.Point) : V.pointSubmodule_2 (V.toAffinePoint l submoduleInProof P) = V.pointSubmodule_2 P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem injectiveSubmodule_3 (l : submoduleInProof) : Function.Injective (V.toAffinePoint l submoduleInProof) := Point.map_injective _

theorem toAffineEqZero_4 (l : submoduleInProof) (hl : l ≠ 0) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), V.pointSubmodule_2 (toAffinePoint_6 l hl + T) = 0 := by
  have hb : Set.BijOn (fun T : (weierstrassCurveSubmodule l).toAffine.Point => -T) (C : Set _) (C : Set _) :=
    ⟨fun T hT => C.neg_mem hT, fun a _ b _ h => neg_injective h,
      fun T hT => ⟨-T, C.neg_mem hT, neg_neg T⟩⟩
  have e := finsum_mem_eq_of_bijOn (f := fun T => V.pointSubmodule_2 (toAffinePoint_6 l hl + -T))
    (g := fun T => V.pointSubmodule_2 (toAffinePoint_6 l hl + T)) _ hb (fun T _ => rfl)
  have h2 : ∀ T, V.pointSubmodule_2 (toAffinePoint_6 l hl + -T) = -V.pointSubmodule_2 (toAffinePoint_6 l hl + T) := fun T => by
    rw [← pointSubmoduleIdentity_16, neg_add, unfoldPointEq]
  simp only [h2] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_neg_distrib] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have e' : (2 : submoduleInProof) * ∑ T ∈ (Set.toFinite (C : Set (weierstrassCurveSubmodule l).toAffine.Point)).toFinset,
      V.pointSubmodule_2 (toAffinePoint_6 l hl + T) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp e').resolve_left two_ne_zero

theorem algebraMapEqX_6 (x : submoduleInProof) : algebraMap submoduleInProof submoduleInProof x = x := rfl

theorem pointSubmoduleIdentity_12 (l : submoduleInProof) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (he : toAffinePoint_6 l hl ∉ C) (U : (weierstrassCurveSubmodule l).toAffine.Point) (hU : U ∈ C) :
    (∀ T ∈ (subsetToFinite l C).toFinset, pointSubmodule (toAffinePoint_6 l hl + U) - pointSubmodule T ≠ 0) ∧
      morGt l C (pointSubmodule (toAffinePoint_6 l hl + U)) =
        ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), pointSubmodule (toAffinePoint_6 l hl + T) -
          ∑ T ∈ (subsetToFinite l C).toFinset, pointSubmodule T ∧
      (-U ≠ U → submatrixIdentity_2 l C (pointSubmodule (toAffinePoint_6 l hl + U)) = 0) := by
  have hSC : ∀ T ∈ C, V.toAffinePoint l submoduleInProof (toAffinePoint_6 l hl + U) ≠ V.toAffinePoint l submoduleInProof T := by
    intro T hT h
    apply he
    have h' := injectiveSubmodule_3 l h
    have : toAffinePoint_6 l hl = T - U := by rw [← h']; abel
    rw [this]
    exact C.sub_mem hT hU
  obtain ⟨-, key⟩ := sNeToFinset l C _ hSC
  have ha : ∀ T ∈ (subsetToFinite l C).toFinset, pointSubmodule (toAffinePoint_6 l hl + U) - pointSubmodule T ≠ 0 := by
    intro T hT
    have := (key T hT).1
    simpa only [pointSubmoduleEqAlgebraMap, algebraMapEqX_6] using this
  have hrep := algebraMapMemToFinset l C (pointSubmodule (V.toAffinePoint l submoduleInProof (toAffinePoint_6 l hl + U))) (fun T hT => (key T hT).1)
  have ev := hrep.ratFuncIdentity
  have hx := ratFuncEqToAffine l hl h1 C _ hSC
  have hy := V.submoduleKey submoduleInProof l hl h1 C submoduleInProof _ hSC
  have tr : ∀ {M : Type} [AddCommMonoid M] (g : (weierstrassCurveSubmodule l).toAffine.Point → M),
      ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), g (toAffinePoint_6 l hl + U + T) =
        ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), g (toAffinePoint_6 l hl + T) := by
    intro M _ g
    have := toAffineIdentity_13 l C U hU (fun P => g (toAffinePoint_6 l hl + P))
    simpa [add_assoc] using this
  have hSb : ∀ T, V.toAffinePoint l submoduleInProof (toAffinePoint_6 l hl + U) + V.toAffinePoint l submoduleInProof T = V.toAffinePoint l submoduleInProof (toAffinePoint_6 l hl + U + T) :=
    fun T => (map_add _ _ _).symm
  simp only [hSb, pointSubmoduleEqAlgebraMap, pointSubmoduleIdentity_17, algebraMapEqX_6] at ev hx hy
  rw [tr (fun P => pointSubmodule P)] at hx
  rw [tr (fun P => V.pointSubmodule_2 P), toAffineEqZero_4] at hy
  refine ⟨ha, ?_, ?_⟩
  · rw [← hx, ev.1, morGt]
  · intro hn
    have hy0 : V.pointSubmodule_2 (toAffinePoint_6 l hl + U) ≠ 0 := by
      intro h0
      apply hn
      have := pIdentity_63 l _ h0
      rw [neg_add, unfoldPointEq] at this
      exact add_left_cancel this
    rw [ev.2] at hy
    have := (mul_eq_zero.mp hy).resolve_left hy0
    rw [← this, submatrixIdentity_2]

theorem toFinsetIdentity_8 (l : submoduleInProof) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)
    [Finite C] (he : toAffinePoint_6 l hl ∉ C) :
    (∀ T ∈ (subsetToFinite l C).toFinset, 0 - pointSubmodule T ≠ 0) ∧
    submatrixIdentity_2 l C 0 * ∏ T ∈ (subsetToFinite l C).toFinset, (0 - pointSubmodule T) =
      ∏ T ∈ (subsetToFinite l C).toFinset, (0 - pointSubmodule (toAffinePoint_6 l hl + T)) := by
  set subringMvPolynomial_2 := (Set.toFinite (C : Set (weierstrassCurveSubmodule l).toAffine.Point)).toFinset with toFiniteToAffine
  have hCf : ∀ U, U ∈ subringMvPolynomial_2 ↔ U ∈ C := by simp [subringMvPolynomial_2]
  have hCs : subringMvPolynomial_2.erase 0 = (subsetToFinite l C).toFinset := by
    ext T
    rw [Finset.mem_erase, hCf, toFinsetIff, and_comm]
  have hx0 : pointSubmodule (toAffinePoint_6 l hl + 0) = 0 := by rw [add_zero]; rfl
  obtain ⟨ha0, hv0Impl, -⟩ := pointSubmoduleIdentity_12 l hl h1 C he 0 C.zero_mem
  rw [hx0] at ha0 hv0Impl
  obtain ⟨hmonImpl, hdegImpl⟩ := monicEqToFinset_2 l C
  have hpn0 : existsIsUnitFactorial_2 l C ≠ 0 := hmonImpl.ne_zero
  set g : (weierstrassCurveSubmodule l).toAffine.Point → submoduleInProof := fun U => pointSubmodule (toAffinePoint_6 l hl + U) with hg
  have hne0 : ∀ U ∈ C, toAffinePoint_6 l hl + U ≠ 0 := by
    intro U hU h
    apply he
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem hU
  have hle : subringMvPolynomial_2.val.map g ≤ (existsIsUnitFactorial_2 l C).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_map]
    by_cases hex : ∃ U0Impl ∈ C, a = g U0Impl
    · obtain ⟨U0Impl, hU0Impl, rfl⟩ := hex
      obtain ⟨haU, hvU, hwUImpl⟩ := pointSubmoduleIdentity_12 l hl h1 C he U0Impl hU0Impl
      have hpe := evalIdentity_336 l C (g U0Impl) haU
      have oneLeExpExp : (existsIsUnitFactorial_2 l C).IsRoot (g U0Impl) := by
        rw [IsRoot, hpe.1, hg]
        simp only
        rw [hvU, ← hv0Impl, sub_self, mul_zero]
      have hsub : subringMvPolynomial_2.filter (fun U => g U0Impl = g U) ⊆ {U0Impl, -U0Impl} := by
        intro U hU
        rw [Finset.mem_filter, hCf] at hU
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases pIdentity_58 l _ _ (hne0 U hU.1) (hne0 U0Impl hU0Impl) hU.2.symm with h | h
        · exact Or.inl (add_left_cancel h)
        · rw [neg_add, unfoldPointEq] at h
          exact Or.inr (add_left_cancel h)
      have hc : (Multiset.filter (fun U => g U0Impl = g U) subringMvPolynomial_2.val).card ≤ ({U0Impl, -U0Impl} : Finset _).card :=
        Finset.card_le_card hsub
      by_cases hn : -U0Impl = U0Impl
      · rw [hn, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hc
        exact hc.trans ((rootMultiplicity_pos hpn0).mpr oneLeExpExp)
      · rw [Finset.card_pair (fun h => hn h.symm)] at hc
        have hderImpl : (derivative (existsIsUnitFactorial_2 l C)).IsRoot (g U0Impl) := by
          rw [IsRoot, hpe.2, hg]
          simp only
          rw [hvU, ← hv0Impl, sub_self, mul_zero, hwUImpl hn, mul_zero, add_zero]
        exact hc.trans ((one_lt_rootMultiplicity_iff_isRoot hpn0).mpr ⟨oneLeExpExp, hderImpl⟩)
    · have : Multiset.filter (fun U => a = g U) subringMvPolynomial_2.val = 0 := by
        rw [Multiset.filter_eq_nil]
        intro U hU h
        exact hex ⟨U, (hCf U).mp hU, h⟩
      rw [this]
      exact Nat.zero_le _
  have hToAffineEqZeroMem : (0 : (weierstrassCurveSubmodule l).toAffine.Point) ∈ subringMvPolynomial_2 := (hCf 0).mpr C.zero_mem
  have hCardEqToFinset : subringMvPolynomial_2.card = (subsetToFinite l C).toFinset.card + 1 := by
    rw [← hCs, Finset.card_erase_of_mem hToAffineEqZeroMem]
    have := Finset.card_pos.mpr ⟨0, hToAffineEqZeroMem⟩
    omega
  have hroots : subringMvPolynomial_2.val.map g = (existsIsUnitFactorial_2 l C).roots :=
    Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.card_map, Finset.card_val, hCardEqToFinset, ← hdegImpl]; exact card_roots' _)
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonImpl
    (by rw [← hroots, Multiset.card_map, Finset.card_val, hCardEqToFinset, hdegImpl])
  rw [← hroots, Multiset.map_map] at hfac
  have hprodImpl : (Multiset.map ((fun a => X - Polynomial.C a) ∘ g) subringMvPolynomial_2.val).prod =
      X * ∏ T ∈ (subsetToFinite l C).toFinset, (X - Polynomial.C (g T)) := by
    change ∏ U ∈ subringMvPolynomial_2, (X - Polynomial.C (g U)) = _
    rw [← Finset.mul_prod_erase subringMvPolynomial_2 (fun U => X - Polynomial.C (g U)) hToAffineEqZeroMem, hCs]
    simp only [hg, hx0, map_zero, sub_zero]
  refine ⟨ha0, ?_⟩
  have hd := (evalIdentity_336 l C 0 ha0).2
  rw [← hfac, hprodImpl, sub_self, mul_zero, zero_add, evalEqToFinset] at hd
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_prod, eval_sub, eval_C] at hd
  rw [mul_comm, ← hd]

end

end IsogenyEstimates.C.MaxSynthPendingDepthAddLeftCancelTheory

namespace IsogenyEstimates.C

open Polynomial IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory IsogenyEstimates.C.MaxSynthPendingDepthAddLeftCancelTheory

theorem submoduleToFinset : SubmoduleCharZeroCondition_20 := by
  intro submoduleInProof _ _ _ l hl h1 C _ he
  obtain ⟨ha0, hm⟩ := toFinsetIdentity_8 l hl h1 C he
  have hNeInProof : ∀ T ∈ (subsetToFinite l C).toFinset, pointSubmodule T ≠ 0 := fun T hT h =>
    ha0 T hT (by rw [h, sub_zero])
  have hstar : ∀ T ∈ (subsetToFinite l C).toFinset, pointSubmodule (T + toAffinePoint_6 l hl) = l / pointSubmodule T := by
    intro T hT
    rw [toFinsetIff] at hT
    exact submoduleInProof_322 submoduleInProof l hl h1 T hT.2 (fun h => he (h ▸ hT.1))
  have hD : ∏ T ∈ (subsetToFinite l C).toFinset, (0 - pointSubmodule T) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha0
  have hw : submatrixIdentity_2 l C 0 = ∏ T ∈ (subsetToFinite l C).toFinset, (l / pointSubmodule T ^ 2) := by
    rw [eq_div_of_mul_eq hD hm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [add_comm, hstar T hT]
    have := hNeInProof T hT
    field_simp
    ring
  rw [MaxSynthPendingDepthAddLeftCancelTheory.mvPolynomialEqAeval_8, ← hw, submatrixIdentity_2, finsum_mem_eq_finite_toFinset_sum _ (subsetToFinite l C), valuationIdentityEqToFinset]
  have key : ∀ T ∈ (subsetToFinite l C).toFinset,
      l * (-((derivative (f l)).eval (pointSubmodule T) / (0 - pointSubmodule T) ^ 2) - 4 * (f l).eval (pointSubmodule T) / (0 - pointSubmodule T) ^ 3) =
        l + (2 * arrIdentity l * pointSubmodule (T + toAffinePoint_6 l hl) + 3 * pointSubmodule (T + toAffinePoint_6 l hl) ^ 2) := by
    intro T hT
    rw [hstar T hT, evalEqMul_3, derivativeEqPow, arrIdentity]
    have := hNeInProof T hT
    field_simp
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end IsogenyEstimates.C
