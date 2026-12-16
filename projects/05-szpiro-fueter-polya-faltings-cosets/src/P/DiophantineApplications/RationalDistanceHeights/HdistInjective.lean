module

public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition
public import P.DiophantineApplications.RationalDistanceHeights.IsFractionRingDivSurjective
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open AbcStatement

private theorem distEqMul_11 {F : Type} [Field F] [CharZero F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ)
    (hφ : ∀ x, φ (τ x) = starRingEnd ℂ (φ x)) (x y : F) :
    ((dist (φ x) (φ y) : ℝ) : ℂ) ^ 2 = φ ((x - y) * τ (x - y)) := by
  rw [map_mul, hφ, Complex.mul_conj, Complex.normSq_eq_norm_sq, map_sub, dist_eq_norm]
  push_cast
  rfl

theorem hdistInjective : CorollariesCondition_198 := by
  intro logHeightLeNum F _ _ τ φ hφ b x y hx hy ⟨t, hdist⟩
  refine ⟨t, (logHeightLeNum F t (2 * b + 1)).2 ?_, hdist⟩
  have hsq : (t : F) ^ 2 = (x - y) * τ (x - y) := by
    apply φ.injective
    rw [← distEqMul_11 τ φ hφ, hdist, map_pow, map_ratCast]
    push_cast
    rfl
  have hpowImpl := Corollaries.powEqMul_3 (t : F) 2
  have hmul := Corollaries.mulLeAdd_2 (x - y) (τ (x - y))
  have hsub := Corollaries.subLeLog x y
  rw [hsq, Nat.cast_ofNat] at hpowImpl
  rw [isFractionRingDivSurjective F τ] at hmul
  have differentiableOnEqExp := Real.log_two_lt_d9
  push_cast
  linarith

end Corollaries.EffectiveNumberFieldBounds
