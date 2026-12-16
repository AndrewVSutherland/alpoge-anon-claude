module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.VAddIsInertiaAt
public import P.EllipticGaloisImages.NonSplitCartan.AsIdealStrictBound
public import P.EllipticGaloisImages.NonSplitCartan.AsIdealIffValuation
public import P.EllipticGaloisImages.NonSplitCartan.VAddAsIdeal
public import P.EllipticGaloisImages.NonSplitCartan.ValuePos

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField

theorem hdiscValuationExistsUniformizer : NumberFieldIsGaloisCondition_30 := by
  intro F L _ _ _ _ _ l w hSubmoduleLeM hl hdisc hw
  obtain ⟨P, hValueNonneg_30, isDedekindDomainHeightOneSpectrum_8⟩ := asIdealStrictBound hl hdisc
  obtain ⟨a, hAsIdealIffValuation⟩ := asIdealIffValuation_3 hl w hw hSubmoduleLeM P hValueNonneg_30
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have hordImpl : vAdd P (π : F) = 1 := by
    simp [vAdd, hπ]
  have key := vAddAsIdeal a w P hAsIdealIffValuation (π : F)
  rw [hordImpl, mul_one] at key
  have hIsIntegralIdentity_3 := valuePos_82 w
  have hPrimeNatAbs : ¬ (asIdealRamificationIdx (F := ℚ) w : ℤ) ∣ vAdd w (a π) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < asIdealRamificationIdx (F := ℚ) w := by exact_mod_cast hIsIntegralIdentity_3
    have h1 : (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m = 1 := by
      rw [hm] at key
      have : (asIdealRamificationIdx (F := ℚ) w : ℤ) * 1 =
          (asIdealRamificationIdx (F := ℚ) w : ℤ) * ((P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m) := by
        linear_combination key
      exact (mul_left_cancel₀ hpos.ne' this).symm
    have h2 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    omega
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  have hwv : Corollaries.AsIdealComapCondition w v := rfl
  obtain ⟨σ, hσ, hNeInProof⟩ := Corollaries.vAddIsInertiaAt hwv (a π) hPrimeNatAbs
  exact ⟨σ, a, hσ, fun h => hNeInProof (RingHom.congr_fun h π)⟩

end Corollaries.LargeModPImage
