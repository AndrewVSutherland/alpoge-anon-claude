module
public import P.SerreUniformityBounds.WeierstrassPFunction.CoeffNotNotEq
public import P.SerreUniformityBounds.WeierstrassPFunction.MvPolynomialEqZero
public import P.SerreUniformityBounds.WeierstrassPFunction.AEqZero
public import P.SerreUniformityBounds.WeierstrassPFunction.AnalyticAtEqDeriv
public import P.SerreUniformityBounds.WeierstrassPFunction.IsPrimitiveRootEqAnalyticAt
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivEqZero

namespace Corollaries

open PowerSeries Complex Filter Topology

public theorem hzeroInr : MvPolynomialPrimeCondition_3 := by
  intro p j₀ u φ A hp h5 hu hφ hA hdegImpl hzeroImpl
  have hMulLeAdd : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨_, _, _, h | h⟩ := hu
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := hu
    · have h4 : ((a : ℂ) + b * θ) ^ 4 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b * θ) * h1 + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
    · have h6Impl : ((a : ℂ) + b * θ) ^ 6 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h6Impl
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ)      = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b - ↑b * θ) * h1    + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
  obtain ⟨g, R, τ₀, ζ, e, a, b, c, d, he, hζ, isSymmInProof_32, hdetImpl, hg, hg0, hg1, hR, hR0Impl, hM0Impl, boundedDegree_139, hMulBound_24,
    primeCondition_23, hOrderEqBy⟩ := isPrimitiveRootEqAnalyticAt hp hu
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have : corollariesInProof_18 a b c d τ₀ = 0 := by simp [corollariesInProof_18, h]
    rw [hM0Impl] at this
    simp [this] at isSymmInProof_32
  have hCoeffInProof_18 : AnalyticAt ℂ (corollariesInProof_18 a b c d) τ₀ := by
    unfold corollariesInProof_18
    fun_prop (disch := exact hcd)
  obtain ⟨ψ, hψ, finsuppSingle_54, hCoeffEqU, hHahnSeries_34⟩ :=
    analyticAtEqDeriv he hζ hg hg0 hg1 hR hR0Impl hCoeffInProof_18 hM0Impl hMulBound_24 primeCondition_23
  rw [boundedDegree_139] at hCoeffEqU
  have hTendstoEqBy_21 : Tendsto (corollariesInProof_18 a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    simpa [hM0Impl] using hCoeffInProof_18.continuousAt.tendsto
  have hrel : ∀ᶠ τ in 𝓝 τ₀,
      modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ) = j₀ + ψ (modularFormUpperHalfPlane τ - j₀) := by
    filter_upwards [hOrderEqBy, hTendstoEqBy_21.eventually hOrderEqBy, hHahnSeries_34] with τ h1 h2 h3
    rw [h2, h1, add_sub_cancel_left, ← h3]
  have hCIdentityIdentity : modularFormUpperHalfPlane τ₀ = j₀ := by
    rw [hOrderEqBy.self_of_nhds, hg0, zero_pow he.ne', add_zero]
  have hnc : ∀ᶠ τ in 𝓝[≠] τ₀, modularFormUpperHalfPlane τ ≠ j₀ := by
    filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne hg1,
      nhdsWithin_le_nhds hOrderEqBy] with τ h1 h2
    rw [h2, hg0] at *
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by simpa using h))
  have hpos : 0 < a * d - b * c := by rw [hdetImpl]; exact_mod_cast hp.pos
  have hDerivEqMul := derivEqZero isSymmInProof_32 hpos hCIdentityIdentity hψ hrel hnc
  have lmulCharpoly_4 := powerSeries_20 hψ finsuppSingle_54 hCoeffEqU hDerivEqMul
  obtain rfl := coeffNotNotEq hMulLeAdd hu0 hφ lmulCharpoly_4
  have logHeightLeFinrank := mvPolynomialEqZero_27 hψ hzeroImpl
  have hContinuousAtEqBy_2 : ContinuousAt modularFormUpperHalfPlane τ₀ := by
    have : ContinuousAt (fun τ ↦ (j₀ : ℂ) + g τ ^ e) τ₀ :=
      continuousAt_const.add (hg.continuousAt.pow e)
    exact this.congr (hOrderEqBy.mono fun τ h ↦ h.symm)
  have hTendstoEqBy_7 : Tendsto (fun τ ↦ modularFormUpperHalfPlane τ - j₀) (𝓝 τ₀) (𝓝 0) := by
    have := hContinuousAtEqBy_2.tendsto.sub_const (j₀ : ℂ)
    rwa [hCIdentityIdentity, sub_self] at this
  have hvan : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ)] A = 0 := by
    filter_upwards [hTendstoEqBy_7.eventually logHeightLeFinrank, hrel] with τ h1 h2
    rw [h2]
    simpa using h1
  exact hA (aEqZero_13 hp hdetImpl hdegImpl isSymmInProof_32 hvan)

end Corollaries
