import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.V.RatFuncAlgebraMapNeZeroTheory

variable {submoduleInProof : Type} [Field submoduleInProof] (d e : Derivation ℤ (RatFunc submoduleInProof) (RatFunc submoduleInProof))

theorem ratFuncEqZero_5 (D : Derivation ℤ (RatFunc submoduleInProof) (RatFunc submoduleInProof)) : D (2 : RatFunc submoduleInProof) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem ratFuncEqZero_6 (D : Derivation ℤ (RatFunc submoduleInProof) (RatFunc submoduleInProof)) : D (3 : RatFunc submoduleInProof) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem ofAddIdentity (subringMonomial comapInProof_2 closedBallMembership X F hcoordEach : RatFunc submoduleInProof) (hHcoordEachIdentity : d F = hcoordEach) (hDLtQ : d subringMonomial = 0) (hdr : d comapInProof_2 = 0)
    (hdn : d closedBallMembership = 0) (hV2 : F * d X ^ 2 = closedBallMembership * (X ^ 3 - 3 * subringMonomial * X + 2 * comapInProof_2)) (hX1 : d X ≠ 0) :
    hcoordEach * d X + 2 * F * d (d X) = 3 * closedBallMembership * (X ^ 2 - subringMonomial) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, ratFuncEqZero_5, ratFuncEqZero_6, smul_eq_mul,
    nsmul_eq_mul, hHcoordEachIdentity, hDLtQ, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem step1Impl (x varLocalHeight primrecGtUnpair_2 subringMonomial comapInProof_2 closedBallMembership decreasingByInProof k1Impl k2Impl submoduleRatFunc X F hcoordEach : RatFunc submoduleInProof)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d varLocalHeight = 0) (hOneIdentity_13 : e varLocalHeight = 1)
    (hDLtQ : d subringMonomial = 0) (heq : e subringMonomial = 2 * subringMonomial * k1Impl - 2 * comapInProof_2 * k2Impl)
    (hdr : d comapInProof_2 = 0) (torsionPoints_2 : e comapInProof_2 = 3 * comapInProof_2 * k1Impl - 3 * subringMonomial ^ 2 * k2Impl)
    (hdn : d closedBallMembership = 0) (residueEqZero_2 : e closedBallMembership = 0) (hda : d decreasingByInProof = 0) (hValueEqZero_66 : d k1Impl = 0) (hValueEqZero_62 : d k2Impl = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - varLocalHeight)) (hF1Impl : hcoordEach = 3 * x ^ 2 - 2 * (1 + varLocalHeight) * x + varLocalHeight)
    (hV1 : X = x + primrecGtUnpair_2 - (hcoordEach * submoduleRatFunc + 2 * F * d submoduleRatFunc))
    (hV2 : F * d X ^ 2 = closedBallMembership * (X ^ 3 - 3 * subringMonomial * X + 2 * comapInProof_2))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * decreasingByInProof * varLocalHeight * (varLocalHeight - 1) = 1) :
    hcoordEach * ((e X - (k2Impl * X ^ 2 + k1Impl * X - 2 * subringMonomial * k2Impl) + 2 * decreasingByInProof * x * (x - 1) * d X -
               k2Impl * F * submoduleRatFunc * d X) / (d X * F)) +
      2 * F * d ((e X - (k2Impl * X ^ 2 + k1Impl * X - 2 * subringMonomial * k2Impl) + 2 * decreasingByInProof * x * (x - 1) * d X -
          k2Impl * F * submoduleRatFunc * d X) / (d X * F)) =
      (k1Impl - k2Impl * primrecGtUnpair_2 - 2 * decreasingByInProof * varLocalHeight) + (2 * decreasingByInProof - k2Impl) * x := by
  have hHcoordEachIdentity : d F = hcoordEach := by
    rw [hF, hF1Impl]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, hOneIdentity_13]
    ring
  have extInProof_17 := ofAddIdentity d subringMonomial comapInProof_2 closedBallMembership X F hcoordEach hHcoordEachIdentity hDLtQ hdr hdn hV2 hX1
  have he2Impl := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, ratFuncEqZero_5, ratFuncEqZero_6, smul_eq_mul,
    nsmul_eq_mul, heF, heq, torsionPoints_2, residueEqZero_2, ← hcomm X] at he2Impl
  obtain ⟨z, ratFunc_83⟩ : ∃ z, z = (e X - (k2Impl * X ^ 2 + k1Impl * X - 2 * subringMonomial * k2Impl) + 2 * decreasingByInProof * x * (x - 1) * d X -
      k2Impl * F * submoduleRatFunc * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← ratFunc_83]
  have hz : z * (d X * F) = e X - (k2Impl * X ^ 2 + k1Impl * X - 2 * subringMonomial * k2Impl) + 2 * decreasingByInProof * x * (x - 1) * d X -
      k2Impl * F * submoduleRatFunc * d X := by
    rw [ratFunc_83]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have hDistStrictBound := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, ratFuncEqZero_5, ratFuncEqZero_6, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, hHcoordEachIdentity, hdx, hDLtQ, hda, hValueEqZero_66, hValueEqZero_62] at hDistStrictBound
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * hDistStrictBound +
    (-z * F * d X + 2 * decreasingByInProof * x * (x - 1) * d X - k2Impl * F * submoduleRatFunc * d X) * extInProof_17 -
    3 * closedBallMembership * (X ^ 2 - subringMonomial) * hz + he2Impl - (3 * k2Impl * X + 3 * k1Impl) * hV2 - k2Impl * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF hF1Impl
  ring1

theorem step2Impl (x varLocalHeight primrecGtUnpair_2 subringMonomial closedBallMembership decreasingByInProof submoduleRatFunc X F hcoordEach : RatFunc submoduleInProof)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d varLocalHeight = 0) (hOneIdentity_13 : e varLocalHeight = 1)
    (hdn : d closedBallMembership = 0) (hdpImpl : d primrecGtUnpair_2 = 0) (hda : d decreasingByInProof = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - varLocalHeight)) (hF1Impl : hcoordEach = 3 * x ^ 2 - 2 * (1 + varLocalHeight) * x + varLocalHeight)
    (hV1 : X = x + primrecGtUnpair_2 - (hcoordEach * submoduleRatFunc + 2 * F * d submoduleRatFunc))
    (extInProof_17 : hcoordEach * d X + 2 * F * d (d X) = 3 * closedBallMembership * (X ^ 2 - subringMonomial))
    (hη : e X = (2 * decreasingByInProof * X ^ 2 + 2 * decreasingByInProof * (primrecGtUnpair_2 + varLocalHeight) * X - 2 * subringMonomial * (2 * decreasingByInProof)) -
      2 * decreasingByInProof * x * (x - 1) * d X + 2 * decreasingByInProof * F * submoduleRatFunc * d X)
    (hn : closedBallMembership ≠ 0) (ha : 2 * decreasingByInProof * varLocalHeight * (varLocalHeight - 1) = 1) :
    hcoordEach * (e submoduleRatFunc + decreasingByInProof * (d X / closedBallMembership + (X + 3 * x - 2 - primrecGtUnpair_2) * submoduleRatFunc + 2 * x * (x - 1) * d submoduleRatFunc - 1)) +
      2 * F * d (e submoduleRatFunc + decreasingByInProof * (d X / closedBallMembership + (X + 3 * x - 2 - primrecGtUnpair_2) * submoduleRatFunc + 2 * x * (x - 1) * d submoduleRatFunc - 1)) =
      (e primrecGtUnpair_2 - decreasingByInProof * (primrecGtUnpair_2 ^ 2 + 2 * varLocalHeight * primrecGtUnpair_2 + varLocalHeight - subringMonomial)) + 0 * x := by
  have hHcoordEachIdentity : d F = hcoordEach := by
    rw [hF, hF1Impl]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, hOneIdentity_13]
    ring
  have hHcoordEachEqAdd : d hcoordEach = 6 * x - 2 * (1 + varLocalHeight) := by
    rw [hF1Impl]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, ratFuncEqZero_5, ratFuncEqZero_6,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have hHcoordEachEqMul : e hcoordEach = -(2 * x - 1) := by
    rw [hF1Impl]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, ratFuncEqZero_5, ratFuncEqZero_6,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, hOneIdentity_13]
    ring
  have hRatFunc_7 := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, ratFuncEqZero_5, smul_eq_mul, hex, heF, hHcoordEachEqMul,
    ← hcomm submoduleRatFunc] at hRatFunc_7
  have hRatFunc_12 := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, ratFuncEqZero_5, smul_eq_mul, hdx, hdpImpl, hHcoordEachIdentity, hHcoordEachEqAdd] at hRatFunc_12
  have hinv : closedBallMembership * closedBallMembership⁻¹ = 1 := mul_inv_cancel₀ hn
  have hHcoordEachEqPow : hcoordEach * (d X * closedBallMembership⁻¹) + 2 * F * (d (d X) * closedBallMembership⁻¹) = 3 * (X ^ 2 - subringMonomial) := by
    linear_combination closedBallMembership⁻¹ * extInProof_17 + 3 * (X ^ 2 - subringMonomial) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, ratFuncEqZero_5,
    ratFuncEqZero_6, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, hdpImpl, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at hRatFunc_12 hHcoordEachEqPow hη ⊢
  subst hRatFunc_12
  subst hV1
  subst hF hF1Impl
  linear_combination hRatFunc_7 - hη + decreasingByInProof * hHcoordEachEqPow - ((2 * x - 1) * submoduleRatFunc + 2 * x * (x - 1) * d submoduleRatFunc) * ha

end IsogenyEstimates.V.RatFuncAlgebraMapNeZeroTheory
