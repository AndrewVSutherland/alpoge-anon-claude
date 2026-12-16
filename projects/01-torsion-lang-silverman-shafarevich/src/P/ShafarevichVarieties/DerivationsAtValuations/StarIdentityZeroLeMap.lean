import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.FractionalIdealMinkowskiBound
import P.ShafarevichVarieties.DerivationsAtValuations.IntNsmulMem
set_option autoImplicit false

namespace ProjectiveVarieties
open NumberField SmoothHypersurfaces

theorem starIdentityZeroLeMap : CramerGeneratesSolutionsGlobalData → NumberFieldFinrankCondition_119 → NumberFieldFinrankCondition_164 := by
  intro o starIdentity_2 N r
  obtain ⟨c₀, h⟩ := starIdentity_2 r
  refine ⟨c₀ ^ N + c₀ * N + c₀ + 2, fun K _ _ hr M D g D0Impl hg => ?_⟩
  generalize hc : c₀ ^ N + c₀ * N + c₀ + 2 = c
  have d := OfRealLtOfRealIffOfNonnegMulLtMulTheory.inrLeCard K
  have q := Nat.zero_le (c₀ ^ N)
  have q' := Nat.zero_le (c₀ * N)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast D0Impl
  obtain ⟨h1, h2⟩ := h K hr (D ^ 2) (Nat.pow_pos D0Impl)
  obtain ⟨γ, t, t0, t1, a, b⟩ := MulNsmulNsmulAddTheory.rangeEqIdeal o.smoothHypersurfaces_5 g D0Impl (DerivationMvPolynomialCondition (c₀ * (D ^ 2 : ℕ) * |(discr K : ℝ)| ^ c₀))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ?_, fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  · rw [mul_pow, ← pow_mul, ← Nat.cast_pow]
    exact OfRealLtOfRealIffOfNonnegMulLtMulTheory.up d (by omega) (by omega)
  · rw [mul_pow, ← mul_assoc, Nat.cast_pow]
    exact mul_le_mul (OfRealLtOfRealIffOfNonnegMulLtMulTheory.up D1 (by omega) (by omega)) (pow_le_pow_right₀ d (by omega)) (by positivity) (by positivity)

end ProjectiveVarieties
