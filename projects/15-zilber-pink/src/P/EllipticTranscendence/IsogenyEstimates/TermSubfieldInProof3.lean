import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.Frame
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.Point

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.C.AddYEquationTheory

open IsogenyEstimates IsogenyEstimates.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem subNeZero_3 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem subNeZero_11 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem subNeZero_17 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem valueNeZero_458 (fr : Frame W) : fr.s ≠ 0 := fun h0 => subNeZero_3 fr (by rw [← fr.sq, h0]; ring)

theorem subringIdentityEqPow_5 (fr : Frame W) : fr.subringIdentity = fr.s ^ 2 := by rw [Frame.subringIdentity, fr.sq]

theorem powIdentity_757 (fr : Frame W) : fr.e 1 = fr.e 0 + fr.s ^ 2 := by linear_combination -fr.sq

theorem lamEqPow_3 (fr : Frame W) : fr.lam = (fr.e 2 - fr.e 0) / fr.s ^ 2 := by rw [Frame.lam, fr.sq]

theorem lamNeZero_6 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (subNeZero_11 fr) (subNeZero_3 fr)

theorem lamNeOne_4 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  rw [Frame.lam, div_eq_one_iff_eq (subNeZero_3 fr)] at h
  exact subNeZero_17 fr (by linear_combination h)

theorem powEqZero_69 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + φ W.b₂ * fr.e i ^ 2 + 2 * φ W.b₄ * fr.e i + φ W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at this
  exact this

theorem powIdentity_342 (fr : Frame W) :
    φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 ∧
      φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 ∧
        φ W.a₆ = -(fr.e 0 * fr.e 1 * fr.e 2) - φ W.a₃ ^ 2 / 4 := by
  have tendstoGtAtTop := powEqZero_69 fr 0
  have r1 := powEqZero_69 fr 1
  have r2 := powEqZero_69 fr 2
  have h10Impl := subNeZero_3 fr
  have memComplSingletonIff := subNeZero_11 fr
  have h21 := subNeZero_17 fr
  have hAlgebraMapAlgebraicClosure : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 1 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h10Impl (by linear_combination r1 - tendstoGtAtTop)
  have hAlgebraMapAlgebraicClosure_2 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 2 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ memComplSingletonIff (by linear_combination r2 - tendstoGtAtTop)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + φ W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination hAlgebraMapAlgebraicClosure_2 - hAlgebraMapAlgebraicClosure)
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have realInProof_35 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have hVAddEqB : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  rw [hb2, realInProof_35, hVAddEqB] at tendstoGtAtTop
  rw [hb2, realInProof_35] at hAlgebraMapAlgebraicClosure
  rw [hb2] at q
  have v2 : φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 := by linear_combination q / 4
  have gLePow : φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 := by
    rw [v2] at hAlgebraMapAlgebraicClosure; linear_combination hAlgebraMapAlgebraicClosure / 4
  refine ⟨v2, gLePow, ?_⟩
  rw [v2, gLePow] at tendstoGtAtTop
  linear_combination tendstoGtAtTop / 4

local notation "subfieldInProof" => AlgebraicClosure K

theorem toAffineIdentity_18 : (W.toAffine⁄subfieldInProof).a₁ = φ W.a₁ := rfl
theorem toAffineIdentity_11 : (W.toAffine⁄subfieldInProof).a₂ = φ W.a₂ := rfl
theorem toAffineIdentity : (W.toAffine⁄subfieldInProof).a₃ = φ W.a₃ := rfl
theorem toAffineIdentity_8 : (W.toAffine⁄subfieldInProof).a₄ = φ W.a₄ := rfl
theorem toAffineIdentity_12 : (W.toAffine⁄subfieldInProof).a₆ = φ W.a₆ := rfl

theorem toAffineEqZero_7 (l : subfieldInProof) : (weierstrassCurveSubmodule l).toAffine.a₁ = 0 := rfl
theorem toAffineEqAdd (l : subfieldInProof) : (weierstrassCurveSubmodule l).toAffine.a₂ = -(1 + l) := rfl
theorem toAffineEqZero (l : subfieldInProof) : (weierstrassCurveSubmodule l).toAffine.a₃ = 0 := rfl
theorem toAffineEqL (l : subfieldInProof) : (weierstrassCurveSubmodule l).toAffine.a₄ = l := rfl
theorem toAffineEqZero_6 (l : subfieldInProof) : (weierstrassCurveSubmodule l).toAffine.a₆ = 0 := rfl

theorem toAffineEqPow_6 (l : subfieldInProof) : (weierstrassCurveSubmodule l).toAffine.Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [weierstrassCurveSubmodule, arrIdentity, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem lamNeZero_7 (fr : Frame W) : (weierstrassCurveSubmodule fr.lam).toAffine.Δ ≠ 0 := by
  rw [toAffineEqPow_6]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (lamNeZero_6 fr)))
    (pow_ne_zero 2 (sub_ne_zero.2 (lamNeOne_4 fr)))

theorem toAffineIffLam (fr : Frame W) (x y : subfieldInProof) :
    (W.toAffine⁄subfieldInProof).Equation x y ↔ (weierstrassCurveSubmodule fr.lam).toAffine.Equation (fr.X x) (fr.Y x y) := by
  obtain ⟨h2, h4, h6Impl⟩ := powIdentity_342 fr
  have hs := valueNeZero_458 fr
  have I : (y ^ 2 + φ W.a₁ * x * y + φ W.a₃ * y) - (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) =
      fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 + fr.lam * fr.X x)) := by
    simp only [Frame.X, Frame.Y, subringIdentityEqPow_5, lamEqPow_3]
    rw [h2, h4, h6Impl, powIdentity_757]
    field_simp
    ring
  rw [equation_iff, equation_iff, toAffineIdentity_18, toAffineIdentity_11, toAffineIdentity, toAffineIdentity_8, toAffineIdentity_12, toAffineEqZero_7, toAffineEqAdd, toAffineEqZero, toAffineEqL, toAffineEqZero_6]
  constructor
  · intro h
    have h0 : fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 +
        fr.lam * fr.X x)) = 0 := by rw [← I]; linear_combination h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (pow_ne_zero 6 hs)
    · linear_combination h0
  · intro h
    linear_combination I + fr.s ^ 6 * h

theorem toAffineNeZero [W.IsElliptic] : (W.toAffine⁄subfieldInProof).Δ ≠ 0 := by
  rw [show (W.toAffine⁄subfieldInProof).Δ = φ W.Δ from WeierstrassCurve.map_Δ _ _]
  exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero

theorem lamToAffine (fr : Frame W) (x y : subfieldInProof) (h : (W.toAffine⁄subfieldInProof).Nonsingular x y) :
    (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (lamNeZero_7 fr)).1 ((toAffineIffLam fr x y).1 h.1)

theorem toAffineSubfield [W.IsElliptic] (fr : Frame W) (x y : subfieldInProof)
    (h : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) : (W.toAffine⁄subfieldInProof).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero toAffineNeZero).1 ((toAffineIffLam fr x y).2 h.1)

theorem toAffineEqLam_3 (fr : Frame W) (x y : subfieldInProof) :
    fr.Y x ((W.toAffine⁄subfieldInProof).negY x y) = (weierstrassCurveSubmodule fr.lam).toAffine.negY (fr.X x) (fr.Y x y) := by
  have hs := valueNeZero_458 fr
  simp only [negY, Frame.Y, subringIdentityEqPow_5, toAffineIdentity_18, toAffineIdentity, toAffineEqZero_7, toAffineEqZero]
  field_simp
  ring

theorem injectiveInProof_162 (fr : Frame W) : Function.Injective fr.X := by
  intro a b h
  simp only [Frame.X, subringIdentityEqPow_5] at h
  exact sub_left_injective ((div_left_inj' (pow_ne_zero 2 (valueNeZero_458 fr))).1 h)

theorem injectiveInProof_250 (fr : Frame W) (x : subfieldInProof) : Function.Injective (fr.Y x) := by
  intro a b h
  simp only [Frame.Y] at h
  have h' := (div_left_inj' (mul_ne_zero (by rw [subringIdentityEqPow_5]; exact pow_ne_zero 2 (valueNeZero_458 fr)) (valueNeZero_458 fr))).1 h
  exact add_right_cancel h'

theorem toAffineEqLam_2 (fr : Frame W) (x1 x2Impl t : subfieldInProof) :
    fr.X ((W.toAffine⁄subfieldInProof).addX x1 x2Impl t) =
      (weierstrassCurveSubmodule fr.lam).toAffine.addX (fr.X x1) (fr.X x2Impl) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := powIdentity_342 fr
  have hs := valueNeZero_458 fr
  simp only [addX, Frame.X, subringIdentityEqPow_5, lamEqPow_3, toAffineIdentity_18, toAffineIdentity_11, toAffineEqZero_7, toAffineEqAdd]
  rw [h2, powIdentity_757]
  field_simp
  ring

theorem toAffineEqLam (fr : Frame W) (x1 x2Impl y1Impl t : subfieldInProof) :
    fr.Y ((W.toAffine⁄subfieldInProof).addX x1 x2Impl t) ((W.toAffine⁄subfieldInProof).addY x1 x2Impl y1Impl t) =
      (weierstrassCurveSubmodule fr.lam).toAffine.addY (fr.X x1) (fr.X x2Impl) (fr.Y x1 y1Impl) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := powIdentity_342 fr
  have hs := valueNeZero_458 fr
  simp only [addY, negAddY, negY, addX, Frame.X, Frame.Y, subringIdentityEqPow_5, lamEqPow_3, toAffineIdentity_18, toAffineIdentity_11, toAffineIdentity, toAffineEqZero_7,
    toAffineEqAdd, toAffineEqZero]
  rw [h2, powIdentity_757]
  field_simp
  ring

theorem lamEqToAffine (fr : Frame W) (x1 x2Impl y1Impl y2 : subfieldInProof) (h1 : (W.toAffine⁄subfieldInProof).Equation x1 y1Impl)
    (h2 : (W.toAffine⁄subfieldInProof).Equation x2Impl y2) (hxy : ¬(x1 = x2Impl ∧ y1Impl = (W.toAffine⁄subfieldInProof).negY x2Impl y2)) :
    (weierstrassCurveSubmodule fr.lam).toAffine.slope (fr.X x1) (fr.X x2Impl) (fr.Y x1 y1Impl) (fr.Y x2Impl y2) =
      ((W.toAffine⁄subfieldInProof).slope x1 x2Impl y1Impl y2 + φ W.a₁ / 2) / fr.s := by
  have hs := valueNeZero_458 fr
  by_cases hx : x1 = x2Impl
  · have hy : y1Impl ≠ (W.toAffine⁄subfieldInProof).negY x2Impl y2 := fun h => hxy ⟨hx, h⟩
    have hyyImpl : y1Impl = y2 := Y_eq_of_Y_ne h1 h2 hx hy
    subst hx
    subst hyyImpl
    have hY : fr.Y x1 y1Impl ≠ (weierstrassCurveSubmodule fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 y1Impl) := by
      rw [← toAffineEqLam_3]
      exact fun h => hy (injectiveInProof_250 fr x1 h)
    rw [slope_of_Y_ne rfl hY, slope_of_Y_ne rfl hy]
    have hL : fr.Y x1 y1Impl - (weierstrassCurveSubmodule fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 y1Impl) =
        (y1Impl - (W.toAffine⁄subfieldInProof).negY x1 y1Impl) / fr.s ^ 3 := by
      simp only [negY, Frame.Y, subringIdentityEqPow_5, toAffineIdentity_18, toAffineIdentity, toAffineEqZero_7, toAffineEqZero]
      field_simp
      ring
    have hDv : y1Impl - (W.toAffine⁄subfieldInProof).negY x1 y1Impl = 2 * y1Impl + φ W.a₁ * x1 + φ W.a₃ := by
      simp only [negY, toAffineIdentity_18, toAffineIdentity]
      ring
    have hD : y1Impl - (W.toAffine⁄subfieldInProof).negY x1 y1Impl ≠ 0 := sub_ne_zero.2 hy
    rw [hL]
    generalize hCastSuccIdentity : y1Impl - (W.toAffine⁄subfieldInProof).negY x1 y1Impl = D at hD hDv ⊢
    obtain ⟨c2, ofNatCond, -⟩ := powIdentity_342 fr
    simp only [Frame.X, Frame.Y, subringIdentityEqPow_5, lamEqPow_3, toAffineIdentity_18, toAffineIdentity_11, toAffineIdentity_8, toAffineEqZero_7, toAffineEqAdd, toAffineEqL]
    rw [c2, ofNatCond, powIdentity_757]
    field_simp
    subst hDv
    ring
  · have hX : fr.X x1 ≠ fr.X x2Impl := fun h => hx (injectiveInProof_162 fr h)
    have hd : x1 - x2Impl ≠ 0 := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx]
    have hDerivativeIdentity_3 : fr.X x1 - fr.X x2Impl = (x1 - x2Impl) / fr.s ^ 2 := by
      simp only [Frame.X, subringIdentityEqPow_5]
      field_simp
      ring
    have differentiableOnBall_3 : fr.Y x1 y1Impl - fr.Y x2Impl y2 = ((y1Impl - y2) + φ W.a₁ * (x1 - x2Impl) / 2) / fr.s ^ 3 := by
      simp only [Frame.Y, subringIdentityEqPow_5]
      field_simp
      ring
    rw [hDerivativeIdentity_3, differentiableOnBall_3]
    generalize x1 - x2Impl = u at hd ⊢
    generalize y1Impl - y2 = v
    field_simp

open Classical in
theorem pointIdentity_9 (fr : Frame W) : fr.mvPolynomialEqAeval = pointInProof fr.X fr.Y (lamToAffine fr) := by
  funext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show (if h' : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (weierstrassCurveSubmodule fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (lamToAffine fr x y h)]
    rfl

theorem addIdentity_1229 (fr : Frame W) (P Q : Pt W) : fr.mvPolynomialEqAeval (P + Q) = fr.mvPolynomialEqAeval P + fr.mvPolynomialEqAeval Q := by
  rw [pointIdentity_9]
  exact pointIdentity_2 fr.X fr.Y (fun t => (t + φ W.a₁ / 2) / fr.s) (lamToAffine fr) (toAffineEqLam_3 fr) (injectiveInProof_162 fr)
    (injectiveInProof_250 fr) (lamEqToAffine fr) (toAffineEqLam_2 fr) (toAffineEqLam fr) P Q

theorem bijectiveInProof_31 [W.IsElliptic] (fr : Frame W) : Function.Bijective fr.mvPolynomialEqAeval := by
  rw [pointIdentity_9]
  refine ⟨injectivePoint fr.X fr.Y (lamToAffine fr) (injectiveInProof_162 fr) (injectiveInProof_250 fr), ?_⟩
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · have hs := valueNeZero_458 fr
    have hX : fr.X (fr.s ^ 2 * u + fr.e 0) = u := by
      simp only [Frame.X, subringIdentityEqPow_5]
      field_simp
      ring
    have hY : fr.Y (fr.s ^ 2 * u + fr.e 0)
        (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2) = v := by
      simp only [Frame.Y, subringIdentityEqPow_5]
      field_simp
      ring
    have hns : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X (fr.s ^ 2 * u + fr.e 0))
        (fr.Y (fr.s ^ 2 * u + fr.e 0)
          (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2)) := by
      rw [hX, hY]
      exact h
    refine ⟨.some _ _ (toAffineSubfield fr _ _ hns), ?_⟩
    rw [pointIdentity_5]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

theorem powIdentity_1198 (l : subfieldInProof) : (weierstrassCurveSubmodule l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp only [weierstrassCurveSubmodule, arrIdentity, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem powIdentity_662 (l : subfieldInProof) : (weierstrassCurveSubmodule l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [weierstrassCurveSubmodule, arrIdentity, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem powIdentity_835 (a s l : subfieldInProof) (hs : s ≠ 0) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l - 1 ≠ 0) :
    (16 * ((a + (a + s ^ 2) + (a + l * s ^ 2)) ^ 2 -
        3 * (a * (a + s ^ 2) + a * (a + l * s ^ 2) + (a + s ^ 2) * (a + l * s ^ 2)))) ^ 3 /
      (16 * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2) =
    (16 * (l ^ 2 - l + 1)) ^ 3 / (16 * l ^ 2 * (l - 1) ^ 2) := by
  have e : (a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2)) =
      s ^ 2 * (l * s ^ 2) * ((l - 1) * s ^ 2) := by ring
  have h1 : (16 : subfieldInProof) * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2 ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
      (mul_ne_zero hAlgebraMapNeZero (pow_ne_zero 2 hs))) (mul_ne_zero hl1Impl (pow_ne_zero 2 hs))))
  have h2 : (16 : subfieldInProof) * l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hAlgebraMapNeZero)) (pow_ne_zero 2 hl1Impl)
  rw [div_eq_div_iff h1 h2]
  ring

theorem lamIdentity_129 [W.IsElliptic] (fr : Frame W) :
    φ W.j = (weierstrassCurveSubmodule fr.lam).c₄ ^ 3 / (weierstrassCurveSubmodule fr.lam).Δ := by
  obtain ⟨h2, h4, h6Impl⟩ := powIdentity_342 fr
  have hs := valueNeZero_458 fr
  have hj : W.j = W.c₄ ^ 3 / W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have hc4Impl : φ W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 -
      3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_add, map_sub,
      map_mul, map_pow, map_ofNat]
    rw [h2, h4]
    ring
  have hD : φ W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rw [h2, h4, h6Impl]
    ring
  have he2Impl : fr.e 2 = fr.e 0 + fr.lam * fr.s ^ 2 := by
    rw [lamEqPow_3]
    field_simp
    ring
  have hl1Impl : fr.lam - 1 ≠ 0 := sub_ne_zero.2 (lamNeOne_4 fr)
  rw [hj, map_div₀, map_pow, hc4Impl, hD, powIdentity_757, he2Impl, powIdentity_1198, powIdentity_662]
  exact powIdentity_835 (fr.e 0) fr.s fr.lam hs (lamNeZero_6 fr) hl1Impl

theorem pointSubmoduleIdentity_21 (fr : Frame W) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hσ : ∀ i, σ (fr.e i) = fr.e i) (P : Pt W) :
    pointSubmodule (fr.mvPolynomialEqAeval (overSpec W σ P)) = σ (pointSubmodule (fr.mvPolynomialEqAeval P)) ∧
      F.pointSubmodule_2 (fr.mvPolynomialEqAeval (overSpec W σ P)) = σ fr.s / fr.s * σ (F.pointSubmodule_2 (fr.mvPolynomialEqAeval P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_⟩
    · show (0 : subfieldInProof) = σ 0
      rw [map_zero]
    · show (0 : subfieldInProof) = σ fr.s / fr.s * σ 0
      rw [map_zero, mul_zero]
  · have hs := valueNeZero_458 fr
    have sizedInProof_31 : σ fr.s ≠ 0 := (_root_.map_ne_zero σ).2 hs
    rw [pointIdentity_9]
    show pointSubmodule (pointInProof fr.X fr.Y (lamToAffine fr) (Point.some _ _ _)) = σ (pointSubmodule (pointInProof fr.X fr.Y (lamToAffine fr) (Point.some x y h))) ∧ _
    rw [pointIdentity_5, pointIdentity_5]
    show fr.X (σ x) = σ (fr.X x) ∧ fr.Y (σ x) (σ y) = σ fr.s / fr.s * σ (fr.Y x y)
    refine ⟨?_, ?_⟩
    · simp only [Frame.X, Frame.subringIdentity, map_div₀, map_sub, hσ]
    · simp only [Frame.Y, Frame.subringIdentity, map_div₀, map_sub, map_add, map_mul, hσ, AlgEquiv.commutes,
        map_ofNat]
      field_simp

end IsogenyEstimates.C.AddYEquationTheory

namespace IsogenyEstimates.C

open IsogenyEstimates IsogenyEstimates.F IsogenyEstimates.C.AddYEquationTheory

theorem toAffineInProof : IsogenyEstimates.C.NumberFieldWeierstrassCurveCondition_106 := fun _ _ _ _ _ fr => ⟨lamNeZero_6 fr, lamNeOne_4 fr⟩

theorem addIdentityBijective : IsogenyEstimates.C.NumberFieldWeierstrassCurveCondition_66 := fun _ _ _ _ _ fr => ⟨lamToAffine fr, addIdentity_1229 fr, bijectiveInProof_31 fr⟩

theorem toAffineInProof_4 : IsogenyEstimates.C.NumberFieldWeierstrassCurveCondition_84 := fun _ _ _ _ _ fr σ hσ P => pointSubmoduleIdentity_21 fr σ hσ P

theorem lamIdentity_117 : IsogenyEstimates.C.NumberFieldWeierstrassCurveCondition_101 := fun _ _ _ _ _ fr => lamIdentity_129 fr

end IsogenyEstimates.C
