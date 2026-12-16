import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleFinrankCondition
import P.EllipticTranscendence.IsogenyEstimates.UnfoldIsSeparable
import P.EllipticTranscendence.IsogenyEstimates.Trunc
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleHcardLinearCombination
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.L.ConstantCoeffMkMemZmultiplesIffMemTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1Impl : L) (hx : x1 ∈ O) (hy : y1Impl ∈ O)

theorem isLocalRingSubmoduleSubfield : IsLocalRing (submoduleSubfield O x1 y1Impl hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (idealMvPolynomial_4 O x1 y1Impl hx hy)))

theorem mvPolynomialSubmoduleSubfield : IsScalarTower O (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (idealMvPolynomial_4 O x1 y1Impl hx hy)))

theorem algebraMapIdentity_129 (q : MvPolynomial (Fin 2) O) :
    isLocalizationLift O x1 y1Impl hx hy (algebraMap (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) q) = mvPolynomialInProof_124 O x1 y1Impl hx hy q :=
  IsLocalization.lift_eq _ _

theorem x1Identity_2 : ((isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) : O) : L) = x1 := by
  rw [submoduleSubfield_22, algebraMapIdentity_129, mvPolynomialInProof_124, MvPolynomial.eval_X]; rfl

theorem mvPolynomialEvalXEq : ((isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_4 O x1 y1Impl hx hy) : O) : L) = y1Impl := by
  rw [submoduleSubfield_4, algebraMapIdentity_129, mvPolynomialInProof_124, MvPolynomial.eval_X]; rfl

theorem isUnitInProof_31 (u : submoduleSubfield O x1 y1Impl hx hy) (hu : IsUnit (isLocalizationLift O x1 y1Impl hx hy u)) : IsUnit u := by
  have := isLocalRingSubmoduleSubfield O x1 y1Impl hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (submoduleSubfield O x1 y1Impl hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (idealMvPolynomial_4 O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy)) (idealMvPolynomial_4 O x1 y1Impl hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (isLocalizationLift O x1 y1Impl hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, algebraMapIdentity_129]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem inverseIdentity_2 {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem isUnitInverse {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem inverseIdentity_9 {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def powerSeries_28 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := IsogenyEstimates.G.powerSeries_11 D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (IsogenyEstimates.G.powerSeriesCoeffDerivative A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (IsogenyEstimates.G.powerSeriesCoeffDerivative A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (IsogenyEstimates.G.powerSeriesCoeffDerivative A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (IsogenyEstimates.G.powerSeriesCoeffDerivative A L D α).1
    simp only [← hΦ, map_add]

theorem powerSeriesIdentity_81 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : powerSeries_28 D α b = IsogenyEstimates.G.powerSeries_11 D α b := rfl

theorem evalEqMul_4 {R : Type*} [CommRing R] (l u : R) : (submoduleZMod_10 l).eval u = u * (u - 1) * (u - l) := by
  simp [submoduleZMod_10]

theorem derivativeEqPow_6 {R : Type*} [CommRing R] (l u : R) :
    (derivative (submoduleZMod_10 l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [submoduleZMod_10, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem evalEqMul_6 {E : Type} [Field E] (l u : E) : (IsogenyEstimates.f l).eval u = u * (u - 1) * (u - l) := by
  simp [IsogenyEstimates.f]

theorem derivativeEqPow_8 {E : Type} [Field E] (l u : E) :
    (derivative (IsogenyEstimates.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [IsogenyEstimates.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end IsogenyEstimates.L.ConstantCoeffMkMemZmultiplesIffMemTheory

namespace IsogenyEstimates.L.ConstantCoeffMkMemZmultiplesIffMemTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

section zmultiplesInProof_6

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1Impl : L) (hx : x1 ∈ O) (hy : y1Impl ∈ O)

theorem elimGtIdentity_3 {E : Type} [Field E] [DecidableEq E] (α : submoduleSubfield O x1 y1Impl hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (hpts : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Nonsingular (α (submoduleSubfield_22 O x1 y1Impl hx hy))
          (α (submoduleSubfield_4 O x1 y1Impl hx hy)))
        (hi : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Nonsingular (α (submoduleSubfield_24 O x1 y1Impl hx hy i).1)
          (α (submoduleSubfield_24 O x1 y1Impl hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : submoduleSubfield O x1 y1Impl hx hy)) (hu2 : IsUnit (2 : submoduleSubfield O x1 y1Impl hx hy))
    (isUnitSubmoduleSubfield : IsUnit (N : submoduleSubfield O x1 y1Impl hx hy))
    (hul : IsUnit (2 * submoduleSubfield_3 O x1 y1Impl hx hy * (submoduleSubfield_3 O x1 y1Impl hx hy - 1)))
    (h1 : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Nonsingular (α (submoduleSubfield_22 O x1 y1Impl hx hy)) (α (submoduleSubfield_4 O x1 y1Impl hx hy)))
    (hordImpl : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (submoduleSubfield_30 O x1 y1Impl hx hy N i) = elimGt (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      pointSubmodule (i • Point.some _ _ h1) = α (submoduleSubfield_24 O x1 y1Impl hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨h1Impl, hi', he⟩ := hpts i hi.1 hi.2
    have heImpl : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [heImpl]
    rfl
  have hC : toAffinePoint_12 (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [toAffinePoint_12, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, hT0Impl⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, hordImpl] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hT0Impl
      · exact h0
    · rintro ⟨k, ⟨hk0Impl, hkN⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨h1Impl, hi', he⟩ := hpts k hk0Impl hkN
      have heImpl : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [heImpl]
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ toAffinePoint_12 (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, hordImpl]; exact hi.2)
      (by rw [Set.mem_Iio, hordImpl]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (submoduleSubfield_24 O x1 y1Impl hx hy i).1) = mvPolynomialBound_2 (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, mvPolynomialBound_2, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have ht1Impl : α (∑ i ∈ Finset.Ioo 0 N, submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_24 O x1 y1Impl hx hy i).1) = linearIndependentIff (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, linearIndependentIff, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, submoduleSubfield_23, derivativeEqPow_6, derivativeEqPow_8]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have ht2Impl : α (∑ i ∈ Finset.Ioo 0 N, (2 * (submoduleZMod_10 (submoduleSubfield_3 O x1 y1Impl hx hy)).eval (submoduleSubfield_24 O x1 y1Impl hx hy i).1 +
      (submoduleSubfield_24 O x1 y1Impl hx hy i).1 * submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_24 O x1 y1Impl hx hy i).1)) = spanIff (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, spanIff, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, submoduleSubfield_23, derivativeEqPow_6, derivativeEqPow_8, evalEqMul_4, evalEqMul_6]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((valuationIdentity (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [valuationIdentity, Nat.card_zmultiples, hordImpl]
  have hDivXIdentity : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [inverseIdentity_2 α _ hu3, map_ofNat]
  have hInverseIdentity_2 : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [inverseIdentity_2 α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have hinImpl : α (Ring.inverse (N : submoduleSubfield O x1 y1Impl hx hy)) = (N : E)⁻¹ := by
    rw [inverseIdentity_2 α _ isUnitSubmoduleSubfield, map_natCast]
  have hInverseEqPow : α (Ring.inverse (9 * (N : submoduleSubfield O x1 y1Impl hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [inverseIdentity_2 α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : submoduleSubfield O x1 y1Impl hx hy)).mul (isUnitSubmoduleSubfield.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have hi2Impl : α (Ring.inverse (2 * (N : submoduleSubfield O x1 y1Impl hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [inverseIdentity_2 α _ (hu2.mul (isUnitSubmoduleSubfield.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have hilImpl : α (Ring.inverse (2 * submoduleSubfield_3 O x1 y1Impl hx hy * (submoduleSubfield_3 O x1 y1Impl hx hy - 1))) = (2 * α (submoduleSubfield_3 O x1 y1Impl hx hy) * (α (submoduleSubfield_3 O x1 y1Impl hx hy) - 1))⁻¹ := by
    rw [inverseIdentity_2 α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * submoduleSubfield_3 O x1 y1Impl hx hy * (submoduleSubfield_3 O x1 y1Impl hx hy - 1))) = IsogenyEstimates.a (α (submoduleSubfield_3 O x1 y1Impl hx hy))
    rw [hilImpl, IsogenyEstimates.a, one_div]
  · show α (((-(1 + submoduleSubfield_3 O x1 y1Impl hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (submoduleSubfield_24 O x1 y1Impl hx hy i).1) *
        Ring.inverse (N : submoduleSubfield O x1 y1Impl hx hy) + submoduleSubfield_3 O x1 y1Impl hx hy) = IsogenyEstimates.P (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, hDivXIdentity, hsx, hinImpl, IsogenyEstimates.P, IsogenyEstimates.p, hn, IsogenyEstimates.arrIdentity]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + submoduleSubfield_3 O x1 y1Impl hx hy)) ^ 2 - 3 * (submoduleSubfield_3 O x1 y1Impl hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_24 O x1 y1Impl hx hy i).1)) * Ring.inverse (9 * (N : submoduleSubfield O x1 y1Impl hx hy) ^ 2)) =
        IsogenyEstimates.Q (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, hInverseEqPow, map_sub, map_mul, map_sub, map_mul, ht1Impl, IsogenyEstimates.Q, hn, IsogenyEstimates.arrIdentity]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + submoduleSubfield_3 O x1 y1Impl hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + submoduleSubfield_3 O x1 y1Impl hx hy)) * (submoduleSubfield_3 O x1 y1Impl hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_24 O x1 y1Impl hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + submoduleSubfield_3 O x1 y1Impl hx hy)) * ∑ i ∈ Finset.Ioo 0 N, submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_24 O x1 y1Impl hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (submoduleZMod_10 (submoduleSubfield_3 O x1 y1Impl hx hy)).eval (submoduleSubfield_24 O x1 y1Impl hx hy i).1 +
            (submoduleSubfield_24 O x1 y1Impl hx hy i).1 * submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_24 O x1 y1Impl hx hy i).1))) *
        Ring.inverse (2 * (N : submoduleSubfield O x1 y1Impl hx hy) ^ 3)) = IsogenyEstimates.R (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, hInverseIdentity_2, hDivXIdentity, hi2Impl, ht1Impl, ht2Impl]
    rw [IsogenyEstimates.R, hn, IsogenyEstimates.arrIdentity]
    ring

theorem elimGtIdentity_2 {E : Type} [Field E] [DecidableEq E] (α : submoduleSubfield O x1 y1Impl hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (hpts : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Nonsingular (α (submoduleSubfield_22 O x1 y1Impl hx hy))
          (α (submoduleSubfield_4 O x1 y1Impl hx hy)))
        (hi : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Nonsingular (α (submoduleSubfield_24 O x1 y1Impl hx hy i).1)
          (α (submoduleSubfield_24 O x1 y1Impl hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : submoduleSubfield O x1 y1Impl hx hy)) (hu2 : IsUnit (2 : submoduleSubfield O x1 y1Impl hx hy))
    (isUnitSubmoduleSubfield : IsUnit (N : submoduleSubfield O x1 y1Impl hx hy))
    (hul : IsUnit (2 * submoduleSubfield_3 O x1 y1Impl hx hy * (submoduleSubfield_3 O x1 y1Impl hx hy - 1)))
    (l' x' y' : E) (hl : α (submoduleSubfield_3 O x1 y1Impl hx hy) = l') (hxx : α (submoduleSubfield_22 O x1 y1Impl hx hy) = x')
    (hyyImpl : α (submoduleSubfield_4 O x1 y1Impl hx hy) = y') (h' : (weierstrassCurveSubmodule l').toAffine.Nonsingular x' y')
    (hordImpl : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (submoduleSubfield_30 O x1 y1Impl hx hy N i) = elimGt l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx hyyImpl
  exact elimGtIdentity_3 O x1 y1Impl hx hy α N hN hpts hu3 hu2 isUnitSubmoduleSubfield hul h' hordImpl i

end zmultiplesInProof_6

end

end IsogenyEstimates.L.ConstantCoeffMkMemZmultiplesIffMemTheory

namespace IsogenyEstimates.L.ConstantCoeffMkMemZmultiplesIffMemTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem mvPolynomialIdentity_18 {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem mvPolynomialEqTop_4 : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have hallImpl : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => hallImpl g

theorem existsDerivation_21 {E : Type} [CommRing E] (δ : E → E) (haddImpl : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ haddImpl
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, haddImpl⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1Impl : L) (hx : x1 ∈ O) (hy : y1Impl ∈ O)

theorem existsDerivationSubmoduleSubfield : ∃ d : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy), AlgebraMapCondition_19 (O := O) d ∧
    d (submoduleSubfield_22 O x1 y1Impl hx hy) = 0 ∧ d (submoduleSubfield_4 O x1 y1Impl hx hy) = 1 := by
  haveI := mvPolynomialSubmoduleSubfield O x1 y1Impl hx hy
  obtain ⟨D', hD', -⟩ := IsogenyEstimates.G.unfoldFormallyEtale O (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy)
    (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, submoduleSubfield_22, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, submoduleSubfield_4, hD', MvPolynomial.pderiv_X]; simp

theorem isUnitDerivation_4 (N : ℕ) (d : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy)) (aevalDerivative_7 : AlgebraMapCondition_19 (O := O) d)
    (hdl : d (submoduleSubfield_3 O x1 y1Impl hx hy) = 0) (hDenLeH : IsUnit (d (submoduleSubfield_5 O x1 y1Impl hx hy N)))
    (hw : IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1))) (isUnitInProof_124 : IsUnit (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) :
    ∃ DA : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy), AlgebraMapCondition_19 (O := O) DA ∧
      DA (submoduleSubfield_3 O x1 y1Impl hx hy) = 1 ∧ DA (submoduleSubfield_5 O x1 y1Impl hx hy N) = 0 := by
  obtain ⟨e, hOMembership_5, hex, hValueNonneg_46⟩ := existsDerivationSubmoduleSubfield O x1 y1Impl hx hy
  have hIsIntegralIdentity_3 : e (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have hOneIdentity_13 : e (submoduleSubfield_3 O x1 y1Impl hx hy) =
      -(2 * submoduleSubfield_4 O x1 y1Impl hx hy * Ring.inverse (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1))) := by
    rw [submoduleSubfield_3, map_sub, hex, Derivation.leibniz, inverseIdentity_9 e _ hw, hIsIntegralIdentity_3, Derivation.leibniz_pow, hValueNonneg_46]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (submoduleSubfield_3 O x1 y1Impl hx hy)) := by
    rw [hOneIdentity_13]; exact (isUnitInProof_124.mul (isUnitInverse _ hw)).neg
  have hInverseIdentity : (Ring.inverse (e (submoduleSubfield_3 O x1 y1Impl hx hy)) • e) (submoduleSubfield_3 O x1 y1Impl hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (submoduleSubfield_3 O x1 y1Impl hx hy)) • e -
    ((Ring.inverse (e (submoduleSubfield_3 O x1 y1Impl hx hy)) • e) (submoduleSubfield_5 O x1 y1Impl hx hy N) * Ring.inverse (d (submoduleSubfield_5 O x1 y1Impl hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, hOMembership_5 c, aevalDerivative_7 c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ hDenLeH, mul_one, sub_self]

end Main

theorem analyticAtHx (zmultiplesInProof_3 : CharZeroAnalyticAtCondition) (zmultiplesInProof_4 : CharZeroAnalyticAtCondition_2) : CharZeroAnalyticAtCondition_3 := by
  classical
  intro L _ _ _ analyticAtInProof x1 y1Impl h N O h5 hordImpl hU hx hy
  obtain ⟨hx', hy', -, -, isUnitInProof_124, -, hw, hAlgebraMapNeZero, hpts⟩ := zmultiplesInProof_3 L analyticAtInProof x1 y1Impl h N O h5 hordImpl hU
  obtain ⟨d, aevalDerivative_7, -, -, hdl, -, listHeightLog, -, hAnalyticAt_10⟩ := zmultiplesInProof_4 L analyticAtInProof x1 y1Impl h N O h5 hordImpl hU hx hy
  have hdu : IsUnit (d (submoduleSubfield_5 O x1 y1Impl hx hy N)) := isUnitInProof_31 O x1 y1Impl hx hy _ hAnalyticAt_10
  refine ⟨isUnitDerivation_4 O x1 y1Impl hx hy N d aevalDerivative_7 hdl hdu hw isUnitInProof_124, ?_⟩
  intro DA hMem_2 hDl isHomogeneousTotalDegree_4 Φ
  have hnatImpl : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have hIsUnitIdentity_10 : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : submoduleSubfield O x1 y1Impl hx hy) := fun k hk => by
    have := hk.map (algebraMap O (submoduleSubfield O x1 y1Impl hx hy)); rwa [map_natCast] at this
  have hIsUnitIdentity_30 : IsUnit ((2 * N : ℕ) : O) := hnatImpl _ (by push_cast; exact hU.1)
  have hIsUnitEqBy_38 : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at hIsUnitIdentity_30; exact isUnit_of_mul_isUnit_left hIsUnitIdentity_30
  have hIsUnitEqBy_21 : IsUnit (2 * (N : submoduleSubfield O x1 y1Impl hx hy)) := by
    have := hIsUnitIdentity_10 _ hIsUnitIdentity_30; push_cast at this; exact this
  have hu2 : IsUnit (2 : submoduleSubfield O x1 y1Impl hx hy) := isUnit_of_mul_isUnit_left hIsUnitEqBy_21
  have isUnitSubmoduleSubfield : IsUnit (N : submoduleSubfield O x1 y1Impl hx hy) := isUnit_of_mul_isUnit_right hIsUnitEqBy_21
  have hu3 : IsUnit (3 : submoduleSubfield O x1 y1Impl hx hy) := by
    have := hIsUnitIdentity_10 3 (hnatImpl 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * submoduleSubfield_3 O x1 y1Impl hx hy * (submoduleSubfield_3 O x1 y1Impl hx hy - 1)) := by
    apply isUnitInProof_31
    have ha : IsUnit (isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_3 O x1 y1Impl hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [hAlgebraMapNeZero]; exact hU.2.2.1)
    have ha1Impl : IsUnit (isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_3 O x1 y1Impl hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [hAlgebraMapNeZero, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : submoduleSubfield O x1 y1Impl hx hy) = ((2 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (hIsUnitEqBy_38.mul ha).mul ha1Impl
  let α0 : submoduleSubfield O x1 y1Impl hx hy →+* L := (algebraMap O L).comp (isLocalizationLift O x1 y1Impl hx hy)
  let S : submoduleSubfield O x1 y1Impl hx hy →+* PowerSeries L := powerSeries_28 DA α0
  let α : submoduleSubfield O x1 y1Impl hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have hSubmoduleSubfieldIdentity_7 : Φ (submoduleSubfield_5 O x1 y1Impl hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (IsogenyEstimates.G.powerSeries_11 DA α0 (submoduleSubfield_5 O x1 y1Impl hx hy N)) = 0
    rw [IsogenyEstimates.G.powerSeries_11, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_5 O x1 y1Impl hx hy N)) = 0
      rw [listHeightLog, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, isHomogeneousTotalDegree_4, Function.iterate_fixed (map_zero DA), map_zero, smul_zero]
  have hPowerSeriesIdentity_9 : Φ (submoduleSubfield_3 O x1 y1Impl hx hy) = PowerSeries.C analyticAtInProof + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (IsogenyEstimates.G.powerSeries_11 DA α0 (submoduleSubfield_3 O x1 y1Impl hx hy)) = _
    rw [IsogenyEstimates.G.powerSeries_11, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_3 O x1 y1Impl hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_3 O x1 y1Impl hx hy)) = analyticAtInProof from hAlgebraMapNeZero]
      simp
    · rw [Function.iterate_one, hDl, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hDl, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero DA), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have hLaurentSeriesIdentity_2 := hpts (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := hLaurentSeriesIdentity_2 1 (by omega) (by omega)
  have hSubmoduleSubfieldIdentity_4 : α (submoduleSubfield_5 O x1 y1Impl hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (submoduleSubfield_5 O x1 y1Impl hx hy N)) = 0
    rw [hS, hSubmoduleSubfieldIdentity_7, map_zero]
  have hxNImpl : α (submoduleSubfield_24 O x1 y1Impl hx hy (N - 1)).1 = α (submoduleSubfield_22 O x1 y1Impl hx hy) := by
    have := hSubmoduleSubfieldIdentity_4; rw [submoduleSubfield_5, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨h1a, hia, hSingleIdentityDivisibility⟩ := hLaurentSeriesIdentity_2 (N - 1) (by omega) (by omega)
  have hPointIdentity_3 : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := hSingleIdentityDivisibility.symm
  obtain ⟨h1b, hib, getDInProof_2⟩ := hLaurentSeriesIdentity_2 (N - 2) (by omega) (by omega)
  have hPointIdentity_2 : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := getDInProof_2.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have wittVector_115 : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 hxNImpl with hyeq | hyeq
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [hPointIdentity_3]; simp only [Point.some.injEq]; exact ⟨hxNImpl, hyeq⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, hPointIdentity_2] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [hPointIdentity_3, Point.neg_some]; simp only [Point.some.injEq]; exact ⟨hxNImpl, hyeq⟩
      rw [hsplit, e1, neg_add_cancel]
  have hordT : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨wittVector_115, fun m hm hm0 => ?_⟩
    obtain ⟨hMeasurableConstIdentity, hi, he⟩ := hLaurentSeriesIdentity_2 m hm0 hm
    have heImpl : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [heImpl]; exact Point.some_ne_zero _
  have hSubmoduleSubfieldIdentity_9 : ∀ i, α (submoduleSubfield_30 O x1 y1Impl hx hy N i) =
      elimGt (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    elimGtIdentity_3 O x1 y1Impl hx hy α N (by omega) hLaurentSeriesIdentity_2 hu3 hu2 isUnitSubmoduleSubfield hul hT hordT
  have hElimGtIdentity_5 : ∀ i, α0 (submoduleSubfield_30 O x1 y1Impl hx hy N i) = elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    elimGtIdentity_2 O x1 y1Impl hx hy α0 N (by omega) (hpts L α0) hu3 hu2 isUnitSubmoduleSubfield hul analyticAtInProof x1 y1Impl hAlgebraMapNeZero
      (x1Identity_2 O x1 y1Impl hx hy) (mvPolynomialEvalXEq O x1 y1Impl hx hy) h hordImpl
  obtain ⟨D0Impl, hD0⟩ := existsDerivation_21 (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @IsogenyEstimates.G.unfoldFormallyEtale ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ D0Impl
  have hLe_2 : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have hZmultiples_3 := hLe_2
  have generatorInProof_11 : ∀ b, α (DA b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (IsogenyEstimates.G.powerSeries_11 DA α0 (DA b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (IsogenyEstimates.G.powerSeries_11 DA α0 b))
    rw [hZmultiples_3, (IsogenyEstimates.G.powerSeriesCoeffDerivative _ L DA α0).2 b]
  have hElimInrGtAdd : α (submoduleSubfield_3 O x1 y1Impl hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C analyticAtInProof + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (submoduleSubfield_3 O x1 y1Impl hx hy)) = _
    rw [hS, hPowerSeriesIdentity_9]
  have hNeInProof : ∀ c : L, α (submoduleSubfield_3 O x1 y1Impl hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [hElimInrGtAdd] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have hSubmoduleSubfieldDistinct_2 : α (submoduleSubfield_3 O x1 y1Impl hx hy) ≠ 0 := by simpa using hNeInProof 0
  have hSubmoduleSubfieldDistinct : α (submoduleSubfield_3 O x1 y1Impl hx hy) ≠ 1 := by simpa using hNeInProof 1
  have hMapAlgebraMapIdentity : δ (α (submoduleSubfield_3 O x1 y1Impl hx hy)) = 1 := by
    rw [hElimInrGtAdd, hZmultiples_3, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hordT]; omega)
  have hV3 := IsogenyEstimates.V.submoduleHcardLinearCombination (LaurentSeries L) (α (submoduleSubfield_3 O x1 y1Impl hx hy)) hSubmoduleSubfieldDistinct_2 hSubmoduleSubfieldDistinct
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ hMapAlgebraMapIdentity
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (submoduleSubfield_30 O x1 y1Impl hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (submoduleSubfield_30 O x1 y1Impl hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (IsogenyEstimates.G.powerSeries_11 DA α0 (submoduleSubfield_30 O x1 y1Impl hx hy N i)) = _
    rw [(IsogenyEstimates.G.powerSeriesCoeffDerivative _ L DA α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (DA (submoduleSubfield_30 O x1 y1Impl hx hy N i)) = α (MvPolynomial.aeval (submoduleSubfield_30 O x1 y1Impl hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (submoduleSubfield_30 O x1 y1Impl hx hy N k)) =
        elimGt (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext hSubmoduleSubfieldIdentity_9
    rw [generatorInProof_11, hSubmoduleSubfieldIdentity_9, hV3 i, mvPolynomialIdentity_18, hf2]
  refine ⟨hSubmoduleSubfieldIdentity_7, hPowerSeriesIdentity_9, hT, hordT, fun i => hSubmoduleSubfieldIdentity_9 i, fun i => ?_⟩
  have key := IsogenyEstimates.G.derivativeSubring (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ mvPolynomialEqTop_4 Ψ hgen (MvPolynomial.X i)
  have finiteIndexInProof_28 : Ψ (MvPolynomial.X i) = Φ (submoduleSubfield_30 O x1 y1Impl hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← finiteIndexInProof_28, key]
  unfold IsogenyEstimates.G.powerSeries_11
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (IsogenyEstimates.G.powerSeries_11 DA α0 _) = _
  rw [IsogenyEstimates.G.powerSeries_11, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, mvPolynomialIdentity_18]
  have hf : (fun k => α0 (submoduleSubfield_30 O x1 y1Impl hx hy N k)) = elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext hElimGtIdentity_5
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end IsogenyEstimates.L.ConstantCoeffMkMemZmultiplesIffMemTheory

namespace IsogenyEstimates.L

theorem zmultiplesInProof_2 : CharZeroAnalyticAtCondition_3 := ConstantCoeffMkMemZmultiplesIffMemTheory.analyticAtHx maxSynthPendingDepthInProof_8 maxSynthPendingDepthInProof_4

end IsogenyEstimates.L
