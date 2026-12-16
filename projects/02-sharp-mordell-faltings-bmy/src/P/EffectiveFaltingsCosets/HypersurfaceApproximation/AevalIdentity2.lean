module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.SubgroupOfCondition_3
open MvPolynomial

theorem aevalIdentity_184 {k K F n : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (ξ : n → K) (x : n → F) (hx : ∀ p : MvPolynomial n k, aeval ξ p = 0 → aeval x p = 0)
    (q : MvPolynomial n k) (hq : aeval x q ≠ 0) :
    ∃ z : Arithmetic.V.PointImpl K F, (aeval ξ q)⁻¹ ∈ z.A ∧ ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval x p := by
  classical
  have hAevalIdentity_21 : aeval ξ q ≠ 0 := fun h => hq (hx q h)
  let L := Localization.Away q
  let isLocalizationAway_7 : L →+* K := IsLocalization.Away.lift q (g := (aeval ξ).toRingHom) (isUnit_iff_ne_zero.mpr hAevalIdentity_21)
  let isLocalizationAway_6 : L →+* F := IsLocalization.Away.lift q (g := (aeval x).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  have hY : ∀ a, isLocalizationAway_7 (algebraMap _ L a) = aeval ξ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hX : ∀ a, isLocalizationAway_6 (algebraMap _ L a) = aeval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hkerImpl : RingHom.ker isLocalizationAway_7.rangeRestrict ≤ RingHom.ker isLocalizationAway_6 := by
    intro h hh
    rw [RingHom.mem_ker] at hh ⊢
    have hh' : isLocalizationAway_7 h = 0 := by
      have := congrArg Subtype.val hh
      simpa using this
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj q h
    have hLamIdentity := congrArg isLocalizationAway_7 ha
    have hOneStrictBound_4 := congrArg isLocalizationAway_6 ha
    rw [map_mul, hh', zero_mul, hY] at hLamIdentity
    have ha0 : aeval x a = 0 := hx a hLamIdentity.symm
    rw [map_mul, map_pow, hX, hX, ha0] at hOneStrictBound_4
    exact (mul_eq_zero.mp hOneStrictBound_4).resolve_right (pow_ne_zero _ hq)
  let φ : isLocalizationAway_7.range →+* F := isLocalizationAway_7.rangeRestrict.liftOfSurjective isLocalizationAway_7.rangeRestrict_surjective ⟨isLocalizationAway_6, hkerImpl⟩
  have hφ : ∀ a, φ (isLocalizationAway_7.rangeRestrict a) = isLocalizationAway_6 a := fun a =>
    RingHom.liftOfSurjective_comp_apply _ _ _ a
  refine ⟨⟨isLocalizationAway_7.range, φ⟩, ⟨IsLocalization.Away.invSelf q, ?_⟩, fun p => ⟨⟨algebraMap _ L p, hY p⟩, ?_⟩⟩
  · have h1 : aeval ξ q * isLocalizationAway_7 (IsLocalization.Away.invSelf q) = 1 := by
      rw [← hY, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    exact eq_inv_of_mul_eq_one_right h1
  · have hmem : aeval ξ p ∈ isLocalizationAway_7.range := ⟨algebraMap _ L p, hY p⟩
    simp only [Arithmetic.V.PointImpl.val, dif_pos hmem]
    have : (⟨aeval ξ p, hmem⟩ : isLocalizationAway_7.range) = isLocalizationAway_7.rangeRestrict (algebraMap _ L p) :=
      Subtype.ext (hY p).symm
    rw [this, hφ, hX]

end Corollaries.LogCotangent.SubgroupOfCondition_3
