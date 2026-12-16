import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem heightOneSpectrumEqFractionalIdeal (S : Finset (Ideal (𝓞 K))) (hK : IdealSpanCondition_4 K (· ∈ S))
    (b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hb : b ≠ 0) :
    ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        FractionalIdeal.count K p b := by
  classical
  obtain ⟨c, I, hc, hbIImpl⟩ := FractionalIdeal.exists_eq_spanSingleton_mul b
  have hI : I ≠ ⊥ := FractionalIdeal.ideal_factor_ne_zero hb hbIImpl
  obtain ⟨J, α, β, hα, hβ, hJImpl, heq, hsupp⟩ := hK I hI
  have hα' : algebraMap (𝓞 K) K α ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hα
  have hβ' : algebraMap (𝓞 K) K β ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hβ
  have hc' : algebraMap (𝓞 K) K c ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc
  set a : K := algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K c with mvPowerSeriesSlice
  have ha : a ≠ 0 := mul_ne_zero hα' hc'
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha), ?_⟩
  intro p hp
  set A := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) a with toFinsetInProof_2
  have hA : A ≠ 0 := by
    rw [toFinsetInProof_2, ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact ha
  have hJ0Impl : (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact hJImpl
  have hB0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hβ'
  have hT0Impl : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
      ((Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha) : Kˣ) : K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact div_ne_zero hβ' ha
  have h1 : A * b = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
      (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    have heq' := congrArg (fun X : Ideal (𝓞 K) => (X : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) heq
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at heq'
    rw [← heq', hbIImpl, toFinsetInProof_2, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, mvPowerSeriesSlice,
      mul_assoc, mul_inv_cancel₀ hc', mul_one]
  have h2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
      ((Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha) : Kˣ) : K) * A =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) := by
    rw [toFinsetInProof_2, FractionalIdeal.spanSingleton_mul_spanSingleton, Units.val_mk0, div_mul_cancel₀ _ ha]
  have hJpImpl : FractionalIdeal.count K p (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
    rw [FractionalIdeal.count_coe K p hJImpl, Nat.cast_eq_zero]
    by_contra hNeInProof
    have hdvd := (Associates.count_ne_zero_iff_dvd hJImpl p.irreducible).mp hNeInProof
    rw [Ideal.dvd_iff_le] at hdvd
    exact hp (hsupp p.asIdeal p.isMaximal hdvd)
  have e1 := congrArg (FractionalIdeal.count K p) h1
  have e2 := congrArg (FractionalIdeal.count K p) h2
  rw [FractionalIdeal.count_mul K p hA hb, FractionalIdeal.count_mul K p hB0 hJ0Impl, hJpImpl] at e1
  rw [FractionalIdeal.count_mul K p hT0Impl hA] at e2
  linarith

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
