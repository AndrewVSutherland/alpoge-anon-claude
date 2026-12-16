import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.C.XEqIffSlopeOfYNeTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof]

theorem existsMvPolynomialAeval_2 (l : submoduleInProof) {x y : submoduleInProof} (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + arrIdentity l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [weierstrassCurveSubmodule] at e
  linear_combination e

theorem toAffineIdentity_14 (l x y : submoduleInProof) : (weierstrassCurveSubmodule l).toAffine.negY x y = -y := by
  simp [negY, weierstrassCurveSubmodule]

theorem evalEqArrIdentity (l x : submoduleInProof) : (f l).eval x = x ^ 3 + arrIdentity l * x ^ 2 + l * x := by
  simp [f, arrIdentity]
  ring

theorem pointSubmoduleIdentity_6 (l : submoduleInProof) (T : (weierstrassCurveSubmodule l).toAffine.Point) : pointSubmodule (-T) = pointSubmodule T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem pointSubmoduleEqZero (l : submoduleInProof) : pointSubmodule (0 : (weierstrassCurveSubmodule l).toAffine.Point) = 0 := rfl

theorem evalEqZero (l RowSubmoduleCondition derivationGtGt_2 sqrtInProof_3 sqrtInProof_4 : submoduleInProof) (hS : (weierstrassCurveSubmodule l).toAffine.Nonsingular RowSubmoduleCondition derivationGtGt_2)
    (hT : (weierstrassCurveSubmodule l).toAffine.Nonsingular sqrtInProof_3 sqrtInProof_4) (hx : RowSubmoduleCondition ≠ sqrtInProof_3) :
    pointSubmodule (Point.some RowSubmoduleCondition derivationGtGt_2 hS + Point.some sqrtInProof_3 sqrtInProof_4 hT) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2 =
      (derivationGtGt_2 - sqrtInProof_4) ^ 2 - (arrIdentity l + RowSubmoduleCondition + sqrtInProof_3) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : RowSubmoduleCondition - sqrtInProof_3 ≠ 0 := sub_ne_zero.mpr hx
  simp only [pointSubmodule, addX, slope_of_X_ne hx]
  simp only [weierstrassCurveSubmodule]
  field_simp
  ring

theorem distBound_4 (c u v : submoduleInProof) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end IsogenyEstimates.C.XEqIffSlopeOfYNeTheory

namespace IsogenyEstimates.C.XEqIffSlopeOfYNeTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof]

theorem pointSubmoduleEqSqrt (l RowSubmoduleCondition derivationGtGt_2 sqrtInProof_3 sqrtInProof_4 : submoduleInProof) (hS : (weierstrassCurveSubmodule l).toAffine.Nonsingular RowSubmoduleCondition derivationGtGt_2)
    (hT : (weierstrassCurveSubmodule l).toAffine.Nonsingular sqrtInProof_3 sqrtInProof_4) (hx : RowSubmoduleCondition ≠ sqrtInProof_3) :
    pointSubmodule (Point.some RowSubmoduleCondition derivationGtGt_2 hS - Point.some sqrtInProof_3 sqrtInProof_4 hT) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2 =
      (derivationGtGt_2 + sqrtInProof_4) ^ 2 - (arrIdentity l + RowSubmoduleCondition + sqrtInProof_3) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, evalEqZero l RowSubmoduleCondition derivationGtGt_2 sqrtInProof_3 _ hS _ hx, toAffineIdentity_14]
  ring

theorem pointSubmoduleDistinct (l : submoduleInProof) (S T : (weierstrassCurveSubmodule l).toAffine.Point) (hS0 : S ≠ 0) (hT0Impl : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : pointSubmodule S ≠ pointSubmodule T := by
  rcases S with _ | ⟨RowSubmoduleCondition, derivationGtGt_2, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨sqrtInProof_3, sqrtInProof_4, hT⟩
  · exact absurd rfl hT0Impl
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem foldrInProof (l : submoduleInProof) (S T : (weierstrassCurveSubmodule l).toAffine.Point) (hS0 : S ≠ 0) (hT0Impl : T ≠ 0)
    (hx : pointSubmodule S ≠ pointSubmodule T) :
    pointSubmodule (S + T) * pointSubmodule (S - T) * (pointSubmodule S - pointSubmodule T) ^ 2 = (pointSubmodule S * pointSubmodule T - l) ^ 2 ∧
      (pointSubmodule (S + T) + pointSubmodule (S - T)) * (pointSubmodule S - pointSubmodule T) ^ 2 =
        2 * (pointSubmodule S + pointSubmodule T) * (pointSubmodule S * pointSubmodule T + l) + 4 * arrIdentity l * pointSubmodule S * pointSubmodule T := by
  rcases S with _ | ⟨RowSubmoduleCondition, derivationGtGt_2, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨sqrtInProof_3, sqrtInProof_4, hT⟩
  · exact absurd rfl hT0Impl
  have hx' : RowSubmoduleCondition ≠ sqrtInProof_3 := hx
  have hP := evalEqZero l RowSubmoduleCondition derivationGtGt_2 sqrtInProof_3 sqrtInProof_4 hS hT hx'
  have hM := pointSubmoduleEqSqrt l RowSubmoduleCondition derivationGtGt_2 sqrtInProof_3 sqrtInProof_4 hS hT hx'
  have eSImpl := existsMvPolynomialAeval_2 l hS
  have eT := existsMvPolynomialAeval_2 l hT
  have hs2Impl : (RowSubmoduleCondition - sqrtInProof_3) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (RowSubmoduleCondition - sqrtInProof_3) ^ 2 = (RowSubmoduleCondition * sqrtInProof_3 - l) ^ 2 ∧ (_ + _) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2 =
    2 * (RowSubmoduleCondition + sqrtInProof_3) * (RowSubmoduleCondition * sqrtInProof_3 + l) + 4 * arrIdentity l * RowSubmoduleCondition * sqrtInProof_3
  constructor
  · apply mul_right_cancel₀ hs2Impl
    linear_combination (pointSubmodule (Point.some RowSubmoduleCondition derivationGtGt_2 hS - Point.some sqrtInProof_3 sqrtInProof_4 hT) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2) * hP +
      ((derivationGtGt_2 - sqrtInProof_4) ^ 2 - (arrIdentity l + RowSubmoduleCondition + sqrtInProof_3) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2) * hM +
      ((derivationGtGt_2 ^ 2 - sqrtInProof_4 ^ 2 + (RowSubmoduleCondition ^ 3 + arrIdentity l * RowSubmoduleCondition ^ 2 + l * RowSubmoduleCondition) - (sqrtInProof_3 ^ 3 + arrIdentity l * sqrtInProof_3 ^ 2 + l * sqrtInProof_3)) -
        2 * (arrIdentity l + RowSubmoduleCondition + sqrtInProof_3) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2) * eSImpl +
      (-(derivationGtGt_2 ^ 2 - sqrtInProof_4 ^ 2 + (RowSubmoduleCondition ^ 3 + arrIdentity l * RowSubmoduleCondition ^ 2 + l * RowSubmoduleCondition) - (sqrtInProof_3 ^ 3 + arrIdentity l * sqrtInProof_3 ^ 2 + l * sqrtInProof_3)) -
        2 * (arrIdentity l + RowSubmoduleCondition + sqrtInProof_3) * (RowSubmoduleCondition - sqrtInProof_3) ^ 2) * eT
  · linear_combination hP + hM + 2 * eSImpl + 2 * eT

theorem evalDistinct_29 (l : submoduleInProof) (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT0Impl : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (pointSubmodule T) ≠ 0 ∧ 4 * (f l).eval (pointSubmodule T) ≠ 0 ∧
      pointSubmodule (T + T) = (pointSubmodule T ^ 2 - l) ^ 2 / (4 * (f l).eval (pointSubmodule T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT0Impl
  have hy : y ≠ (weierstrassCurveSubmodule l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := toAffineIdentity_14 l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := existsMvPolynomialAeval_2 l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [evalEqArrIdentity]; linear_combination (-4) * e
  have hEvalNePowNeZero : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => hEvalNePowNeZero (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), hEvalNePowNeZero, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (weierstrassCurveSubmodule l).toAffine.slope x x y y with hLdef
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * arrIdentity l * x + l := by
    rw [hLdef, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [weierstrassCurveSubmodule]
  rw [eq_div_iff hEvalNePowNeZero, evalEqArrIdentity]
  simp only [addX, weierstrassCurveSubmodule]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * arrIdentity l * x + l)) * hL - 4 * L ^ 2 * e

theorem pointSubmoduleIdentity_14 (l : submoduleInProof) (hl : l ≠ 0) (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT0Impl : T ≠ 0)
    (hTe : T ≠ toAffinePoint_6 l hl) : pointSubmodule (T + toAffinePoint_6 l hl) = l / pointSubmodule T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT0Impl
  have e := existsMvPolynomialAeval_2 l h
  have hx : x ≠ 0 := by
    intro hx0
    apply hTe
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [toAffinePoint_6, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show pointSubmodule (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (weierstrassCurveSubmodule l).toAffine.slope x 0 y 0 with hLdef
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [hLdef, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, weierstrassCurveSubmodule]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem arrIdentityEqEval (l x : submoduleInProof) :
    2 * (x + x) * (x * x + l) + 4 * arrIdentity l * x * x = 4 * (f l).eval x := by
  rw [evalEqArrIdentity]; ring

theorem polynomialIdentity_174 (c b s2 u v : submoduleInProof) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [distBound_4, h1, h2]

theorem pointSubmoduleDistinct_4 [CharZero submoduleInProof] (l : submoduleInProof) (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT0Impl : T ≠ 0)
    (hc : pointSubmodule T * pointSubmodule T ≠ l) :
    (T + T ≠ 0 → pointSubmodule (T + T) ≠ 0) ∧
      (pointSubmodule T * pointSubmodule T - l) ^ 2 * (pointSubmodule (T + T))⁻¹ = 4 * (f l).eval (pointSubmodule T) := by
  have hc2Impl : (pointSubmodule T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, pointSubmoduleEqZero, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl hT0Impl
    have hy : y = (weierstrassCurveSubmodule l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [toAffineIdentity_14] at hy
    have hy0 : y = 0 := by
      have : (2 : submoduleInProof) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := existsMvPolynomialAeval_2 l h
    show 0 = 4 * (f l).eval x
    rw [evalEqArrIdentity]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, hEvalNePowNeZero, hx2⟩ := evalDistinct_29 l T hT0Impl h2
    have hNeInProof : pointSubmodule (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero hc2Impl hEvalNePowNeZero
    refine ⟨fun _ => hNeInProof, ?_⟩
    rw [hx2, inv_div, show (pointSubmodule T * pointSubmodule T - l) ^ 2 = (pointSubmodule T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ hc2Impl]

end

end IsogenyEstimates.C.XEqIffSlopeOfYNeTheory

namespace IsogenyEstimates.C

open Polynomial WeierstrassCurve.Affine

theorem submoduleFoldr_2 : SubmoduleCharZeroCondition_8 := by
  intro submoduleInProof _ _ _ l _ _ S T hS0 hT0Impl h1 h2
  exact XEqIffSlopeOfYNeTheory.foldrInProof l S T hS0 hT0Impl (XEqIffSlopeOfYNeTheory.pointSubmoduleDistinct l S T hS0 hT0Impl h1 h2)

theorem polynomialEvalAddGt : SubmoduleDerivativeCondition := by
  intro submoduleInProof _ l RowSubmoduleCondition sqrtInProof_3
  simp [f, arrIdentity]
  ring

theorem submoduleTwoNsmul : SubmoduleCharZeroCondition_13 := by
  intro submoduleInProof _ _ _ l _ _ T hT0Impl h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := XEqIffSlopeOfYNeTheory.evalDistinct_29 l T hT0Impl h2
  exact ⟨hf, hx⟩

theorem submoduleInProof_322 : SubmoduleCharZeroCondition_26 := by
  intro submoduleInProof _ _ _ l hl _ T hT0Impl hTe
  exact XEqIffSlopeOfYNeTheory.pointSubmoduleIdentity_14 l hl T hT0Impl hTe

theorem submodulePointSubmodule_2 : SubmoduleCharZeroCondition_21 := by
  intro submoduleInProof _ _ _ l _ _ S T hS0 hT0Impl hc
  by_cases hx : pointSubmodule S = pointSubmodule T
  · rcases S with _ | ⟨RowSubmoduleCondition, derivationGtGt_2, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨sqrtInProof_3, sqrtInProof_4, hT⟩
    · exact absurd rfl hT0Impl
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨hNeInProof, hmul⟩ := XEqIffSlopeOfYNeTheory.pointSubmoduleDistinct_4 l _ hT0Impl hc
      rw [sub_self, XEqIffSlopeOfYNeTheory.pointSubmoduleEqZero, inv_zero]
      refine ⟨hNeInProof, fun h' => absurd rfl h', XEqIffSlopeOfYNeTheory.polynomialIdentity_174 _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, XEqIffSlopeOfYNeTheory.arrIdentityEqEval]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [XEqIffSlopeOfYNeTheory.pointSubmoduleIdentity_6] at hc
      obtain ⟨hNeInProof, hmul⟩ := XEqIffSlopeOfYNeTheory.pointSubmoduleDistinct_4 l _ hT0Impl hc
      rw [neg_add_cancel, show -Point.some sqrtInProof_3 sqrtInProof_4 hT - Point.some sqrtInProof_3 sqrtInProof_4 hT =
        -(Point.some sqrtInProof_3 sqrtInProof_4 hT + Point.some sqrtInProof_3 sqrtInProof_4 hT) by abel]
      simp only [XEqIffSlopeOfYNeTheory.pointSubmoduleIdentity_6, XEqIffSlopeOfYNeTheory.pointSubmoduleEqZero, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => hNeInProof (fun h2 => h' (by rw [h2, neg_zero])),
        XEqIffSlopeOfYNeTheory.polynomialIdentity_174 _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, XEqIffSlopeOfYNeTheory.arrIdentityEqEval]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := XEqIffSlopeOfYNeTheory.foldrInProof l S T hS0 hT0Impl hx
    have hc0 : (pointSubmodule S * pointSubmodule T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (pointSubmodule S - pointSubmodule T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : pointSubmodule (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : pointSubmodule (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, XEqIffSlopeOfYNeTheory.polynomialIdentity_174 _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end IsogenyEstimates.C
