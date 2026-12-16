module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormDiscriminant

@[expose] public section

namespace Corollaries.LargeModPImage


open UpperHalfPlane Filter

theorem existsAnalyticAtNhds {f : ℂ → ℂ} {τ : ℍ} (hf : AnalyticAt ℂ f τ)
    (h0 : modularFormDiscriminant τ ≠ 0) (h1728 : modularFormDiscriminant τ ≠ 1728) (e : ℕ) (he : (e : ℕ∞) ≤ analyticOrderAt f τ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H τ ∧
      (∀ᶠ z in nhds (τ : ℂ), f z = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ) ^ e * H z) ∧
      (analyticOrderAt f τ = e → H τ ≠ 0) := by
  set u : ℂ → ℂ := fun z => modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ with starProjectionInProof
  have hu1 : analyticOrderAt u τ = 1 := by
    simpa [h0, h1728] using modularFormDiscriminant_5 τ
  have hua : AnalyticAt ℂ u τ := (analyticOrderAt_ne_zero.1 (by rw [hu1]; exact one_ne_zero)).1
  obtain ⟨v, hva, hv0Impl, hvu⟩ := (hua.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast hu1)
  by_cases htop : analyticOrderAt f τ = ⊤
  · refine ⟨0, analyticAt_const, ?_, fun h => absurd (htop.symm.trans h) (ENat.top_ne_natCast e)⟩
    filter_upwards [analyticOrderAt_eq_top.1 htop] with z hz
    simp [hz]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    have castHomIdentity : e ≤ k := by exact_mod_cast (hk ▸ he)
    obtain ⟨g, hga, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast (n := k)).1 hk.symm
    have hvc : ContinuousAt v τ := hva.continuousAt
    have hvne : ∀ᶠ z in nhds (τ : ℂ), v z ≠ 0 := hvc.eventually_ne hv0Impl
    refine ⟨fun z => (z - τ) ^ (k - e) * g z / v z ^ e, ?_, ?_, ?_⟩
    · exact (((analyticAt_id.sub analyticAt_const).pow _).mul hga).div (hva.pow e)
        (pow_ne_zero e hv0Impl)
    · filter_upwards [hfg, hvu, hvne] with z hfz hDistLeO hValuationEqOne_3
      have hOfComplexEqMul : modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ = (z - τ) * v z := by
        simpa [starProjectionInProof] using hDistLeO
      rw [hfz, hOfComplexEqMul, smul_eq_mul, mul_pow]
      have hk' : k = e + (k - e) := (Nat.add_sub_cancel' castHomIdentity).symm
      conv_lhs => rw [hk', pow_add]
      field_simp
    · intro hfe
      have hKIdentity_2 : k = e := by exact_mod_cast hk.trans hfe
      subst hKIdentity_2
      simp [hg0, hv0Impl]

end Corollaries.LargeModPImage
