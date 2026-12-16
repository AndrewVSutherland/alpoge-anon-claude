import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff

namespace Arithmetic.Hyperbolic

private lemma singleIdentity_113 {N k : ℕ} (B : Fin k → Space N)
    (hB : LinearIndependent ℂ B) :
    ∃ Λ : Space N →L[ℂ] (Fin k → ℂ), ∀ j, Λ (B j) = Pi.single j 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ B)
    (LinearMap.ker_eq_bot.mpr hB.fintypeLinearCombination_injective)
  refine ⟨LinearMap.toContinuousLinearMap g, fun j => ?_⟩
  have h := congrArg (fun h => h (Pi.single j (1 : ℂ))) hg
  simpa using h

private lemma fEqG_36 {n : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : Space n →L[ℂ] M} (h : ∀ j, f (tendstoGtAtTop_3 j) = g (tendstoGtAtTop_3 j)) : f = g := by
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℂ (Fin n)).ext fun j => ?_
  simpa [tendstoGtAtTop_3] using h j

private lemma contDiffAtContDiffWithinAtGt {N : ℕ} (ℓ : Space N →L[ℂ] ℂ) (k : Space N → ℝ)
    (y₀ : Space N) (r : ℝ) (hk : ContDiff ℝ ∞ k) (hr : r < ‖y₀‖)
    (hzeroImpl : ∀ z, r < dist z y₀ → k z = 0) :
    ContDiffOnCondition fun y => k ((ℓ y)⁻¹ • y) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hℓ : ℓ y = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hynImpl : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set R := ‖y₀‖ + r with hR
      have h1 : ∀ᶠ z in 𝓝 y, ‖y‖ / 2 < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      have h2 : ∀ᶠ z in 𝓝 y, ‖ℓ z‖ * R < ‖y‖ / 2 := by
        refine ((continuous_norm.comp ℓ.continuous).mul continuous_const).continuousAt.eventually_lt
          continuousAt_const ?_
        simp [hℓ, hynImpl]
      filter_upwards [h1, h2] with z hz1Impl hz2
      apply hzeroImpl
      by_cases hz : ℓ z = 0
      · simpa [hz, dist_eq_norm] using hr
      · have hpos : 0 < ‖ℓ z‖ := norm_pos_iff.mpr hz
        have hbig : R < ‖(ℓ z)⁻¹ • z‖ := by
          rw [norm_smul, norm_inv, lt_inv_mul_iff₀ hpos]
          linarith
        have := norm_sub_norm_le ((ℓ z)⁻¹ • z) y₀
        rw [dist_eq_norm]
        linarith
    · have hp : ContDiffAt ℂ ∞ (fun y => (ℓ y)⁻¹ • y) y :=
        (ℓ.contDiff.contDiffAt.inv hℓ).smul contDiffAt_id
      exact hk.contDiffAt.comp y (hp.restrict_scalars ℝ)
  · refine congrArg k ?_
    by_cases hℓ : ℓ y = 0
    · simp [hℓ]
    · rw [map_smul, smul_eq_mul, smul_smul, mul_inv, mul_assoc, mul_comm (ℓ y)⁻¹ c, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]

theorem singleIdentityFderiv : SpaceAnalyticAtCondition := by
  intro N n χ t₀ ψ hχ hB hψ
  obtain ⟨Λ, hΛ⟩ := singleIdentity_113 _ hB
  set fderivInProof_28 := fderiv ℂ χ t₀
  set y₀ := χ t₀ with hy₀
  let ℓ : Space N →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp Λ
  let L : Space N →L[ℂ] Space n :=
    ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j.succ).comp Λ
  have hContDiffAt_3 : ℓ y₀ = 1 := by
    have := hΛ 0
    simp [spaceInProof] at this
    simp [ℓ, y₀, this]
  have hContDiffAt_5 : L y₀ = 0 := by
    have := hΛ 0
    simp [spaceInProof] at this
    ext j
    simp [L, y₀, this, Fin.succ_ne_zero]
  have hBoundedDegreeIdentity_5 : ℓ.comp fderivInProof_28 = 0 := by
    refine fEqG_36 fun j => ?_
    have := hΛ j.succ
    simp [spaceInProof] at this
    simp [ℓ, fderivInProof_28, this, (Fin.succ_ne_zero j).symm]
  have hderivLift : L.comp fderivInProof_28 = ContinuousLinearMap.id ℂ _ := by
    refine fEqG_36 fun j => ?_
    have := hΛ j.succ
    simp [spaceInProof, tendstoGtAtTop_3] at this
    ext i
    simp [L, fderivInProof_28, tendstoGtAtTop_3, this, Pi.single_apply]
  have hHasFDerivAtEqDifferentiableAt : HasFDerivAt χ fderivInProof_28 t₀ := hχ.differentiableAt.hasFDerivAt
  set G : Space n → Space n := fun t => (ℓ (χ t))⁻¹ • L (χ t)
  have hCoeffMemSubring : ContDiffAt ℂ ω G t₀ := by
    have hasCompactSupportInProof_8 : ContDiffAt ℂ ω χ t₀ := hχ.contDiffAt
    exact ((ℓ.contDiff.contDiffAt.comp t₀ hasCompactSupportInProof_8).inv (by simpa [y₀] using hContDiffAt_3.symm ▸ one_ne_zero)).smul
      (L.contDiff.contDiffAt.comp t₀ hasCompactSupportInProof_8)
  have differentiableAtInProof_33 : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ (Space n) : Space n →L[ℂ] Space n)) t₀ := by
    have h1 : HasFDerivAt (fun t => ℓ (χ t)) (ℓ.comp fderivInProof_28) t₀ := ℓ.hasFDerivAt.comp t₀ hHasFDerivAtEqDifferentiableAt
    have h1Impl := (hasDerivAt_inv (show ℓ (χ t₀) ≠ 0 by simp [← hy₀, hContDiffAt_3])).hasFDerivAt.comp t₀ h1
    have h2 : HasFDerivAt (fun t => L (χ t)) (L.comp fderivInProof_28) t₀ := L.hasFDerivAt.comp t₀ hHasFDerivAtEqDifferentiableAt
    refine (h1Impl.smul h2).congr_fderiv ?_
    rw [hBoundedDegreeIdentity_5, hderivLift]
    simp [← hy₀, hContDiffAt_3, hContDiffAt_5]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set H := hCoeffMemSubring.localInverse differentiableAtInProof_33 hn
  have hHc : ContDiffAt ℂ ω H (G t₀) := hCoeffMemSubring.to_localInverse differentiableAtInProof_33 hn
  have hleft : ∀ᶠ t in 𝓝 t₀, H (G t) = t := (hCoeffMemSubring.hasStrictFDerivAt' differentiableAtInProof_33 hn).eventually_left_inverse
  have hContDiffAt_4 : G t₀ = L y₀ := by simp [G, ← hy₀, hContDiffAt_3]
  have hHleftIdentity : H (G t₀) = t₀ := hleft.self_of_nhds
  have hsmImpl : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z => ψ (H (L z))) z := by
    have hBlockTriangularEqBy : Tendsto L (𝓝 y₀) (𝓝 (G t₀)) := by
      rw [hContDiffAt_4]; exact L.continuous.tendsto y₀
    have hHt : Tendsto H (𝓝 (G t₀)) (𝓝 t₀) := by
      simpa [hHleftIdentity] using hHc.continuousAt.tendsto
    have e1 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℂ ω H (L z) := hBlockTriangularEqBy.eventually (hHc.eventually (by simp))
    have e2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ ψ (H (L z)) := hBlockTriangularEqBy.eventually (hHt.eventually hψ)
    filter_upwards [e1, e2] with z hz1Impl hz2
    exact hz2.comp z (((hz1Impl.of_le le_top).restrict_scalars ℝ).comp z (L.contDiff.contDiffAt.restrict_scalars ℝ))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hsmImpl
  have hNormEqNormPosIff_7 : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h => by simp [h] at hContDiffAt_3
  set ρ := min (r₀ / 2) (‖y₀‖ / 2)
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have aevalInProof_88 : ρ ≤ ‖y₀‖ / 2 := min_le_right _ _
  let β : ContDiffBump y₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  let k : Space N → ℝ := fun z => β z * ψ (H (L z))
  have hzeroImpl : ∀ z, ρ < dist z y₀ → k z = 0 := fun z hz => by
    simp [k, β.zero_of_le_dist (x := z) (by exact hz.le)]
  have hk : ContDiff ℝ ∞ k := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : dist z y₀ < r₀
    · exact β.contDiff.contDiffAt.mul (hball z hz)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hlt : ρ < dist z y₀ := by linarith [not_lt.mp hz]
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_id.dist continuous_const).continuousAt hlt] with w hw
      exact hzeroImpl w hw
  refine ⟨fun y => k ((ℓ y)⁻¹ • y), contDiffAtContDiffWithinAtGt ℓ k y₀ ρ hk (by linarith) hzeroImpl, ?_⟩
  have hasCompactSupportInProof_8 := hχ.continuousAt
  have hpc : ContinuousAt (fun t => (ℓ (χ t))⁻¹ • χ t) t₀ :=
    ((ℓ.continuous.continuousAt.comp hasCompactSupportInProof_8).inv₀ (by simp [← hy₀, hContDiffAt_3])).smul hasCompactSupportInProof_8
  have hptImpl : Tendsto (fun t => (ℓ (χ t))⁻¹ • χ t) (𝓝 t₀) (𝓝 y₀) := by
    simpa [← hy₀, hContDiffAt_3] using hpc.tendsto
  have hinImpl : ∀ᶠ t in 𝓝 t₀, (ℓ (χ t))⁻¹ • χ t ∈ closedBall y₀ (ρ / 2) :=
    hptImpl.eventually (closedBall_mem_nhds y₀ (by linarith))
  filter_upwards [hinImpl, hleft] with t ht1Impl ht2Impl
  have hL : L ((ℓ (χ t))⁻¹ • χ t) = G t := by simp [G]
  simp only [k]
  rw [β.one_of_mem_closedBall ht1Impl, hL, ht2Impl, one_mul]

end Arithmetic.Hyperbolic
