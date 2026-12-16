module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HzeroSiegel
import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex Filter Topology

private lemma expIdentity_152 {g M : ℕ} (hM : 0 < M) (σ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    expInProof_2 M σ z ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CharZeroDerivationRankGermData g M) =
      expInProof_18 σ 0 0 z := by
  rw [expIdentity_22]
  have h0 : arithmeticAbelianHeights_12 M (fun _ : Fin g => (⟨0, hM⟩ : Fin M)) = 0 := by
    funext j; simp [arithmeticAbelianHeights_12]
  simp only [h0]

theorem hLHSInProof (hL : MatrixSymplecticGroupCondition_2)
    (hS : MatrixSymplecticGroupCondition_20) : MatrixSymplecticGroupCondition_6 := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂, by positivity, fun M hM hdivImpl γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨-, rfl⟩ := hL' M hM (dvd_trans ⟨2 * K₂, by ring⟩ hdivImpl) γ hγ hcong τ hτ A h hθ
  have hDvdTrans_3 : ArithmeticAbelianHeightsCondition_3 K₂ γ := fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K₁, by ring⟩ hdivImpl)) (hcong i j)
  have hMBound_9 : 2 ∣ M := dvd_trans ⟨K₁ * K₂, by ring⟩ hdivImpl
  have hsq := hS' γ hγ hDvdTrans_3 τ hτ
  have hτ' : SiegelImpl (matrixInProof_64 γ τ) := (castToBlocks_2 g γ hγ τ hτ).2.1
  set P := (matrixInProof_87 γ τ)⁻¹ᵀ with hP
  set d := (matrixInProof_87 γ τ).det with hd
  set E : (Fin g → ℂ) → ℂ := fun z => exp (2 * Real.pi * I * (z ⬝ᵥ
    ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * P) *ᵥ z)) with hE
  set c₀ : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) with hc₀
  have mvPolynomialInProof : ∀ z, (h z ^ 2 - d * E z) * expInProof_18 τ 0 0 z ^ 2 = 0 := by
    intro z
    have e := hθ z c₀
    rw [hc₀, expIdentity_152, expIdentity_152] at e
    have e2 := hsq z
    rw [e] at e2
    simp only [hE]
    linear_combination e2
  obtain ⟨c₁, hc₁⟩ := hzeroSiegel g M hMBound_9 hM τ hτ
  set Φ : (Fin g → ℂ) → ℂ := fun z => expInProof_2 M (matrixInProof_64 γ τ) (P *ᵥ z) c₁ ^ 2 -
    d * E z * expInProof_2 M τ z c₁ ^ 2 with hΦ
  have hExpIdentity_79 : ∀ z, Φ z * expInProof_18 τ 0 0 z ^ 2 = 0 := by
    intro z
    simp only [hΦ]
    rw [hθ z c₁]
    linear_combination expInProof_2 M τ z c₁ ^ 2 * mvPolynomialInProof z
  have coeffInProof_58 : Continuous Φ := by
    have h1 : Continuous fun w => expInProof_2 M (matrixInProof_64 γ τ) w c₁ :=
      continuousOn_univ.mp (lamLamBound g M _ hτ' c₁).continuousOn
    have h2 : Continuous fun w => expInProof_2 M τ w c₁ :=
      continuousOn_univ.mp (lamLamBound g M _ hτ c₁).continuousOn
    have h3 : Continuous E := by
      simp only [hE]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
    exact ((h1.comp (continuous_const.matrix_mulVec continuous_id)).pow 2).sub
      ((continuous_const.mul h3).mul (h2.pow 2))
  have evalIdentity_510 : ∃ᶠ z in 𝓝 (0 : Fin g → ℂ), expInProof_18 τ 0 0 z ≠ 0 := by
    by_contra hNeInProof
    rw [Filter.not_frequently] at hNeInProof
    have logHeightLeFinrank : (fun z => expInProof_2 M τ z c₀) =ᶠ[𝓝 0] 0 :=
      hNeInProof.mono fun z hz => by simpa [hc₀, expIdentity_152] using hz
    have hzeroImpl := (lamLamBound g M τ hτ c₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) logHeightLeFinrank
    obtain ⟨z, hz⟩ := lamBoundAlgebraMap g M τ hτ c₀
    exact hz (hzeroImpl (Set.mem_univ z))
  have mvPowerSeriesConstantCoeff_4 : Φ 0 = 0 := by
    by_contra hNeInProof
    have logHeightLeFinrank : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), Φ z ≠ 0 := coeffInProof_58.continuousAt.eventually_ne hNeInProof
    obtain ⟨z, hz₁, hz₂⟩ := (evalIdentity_510.and_eventually logHeightLeFinrank).exists
    exact mul_ne_zero hz₂ (pow_ne_zero 2 hz₁) (hExpIdentity_79 z)
  have hE0 : E 0 = 1 := by simp [hE]
  have e1 := hθ 0 c₁
  rw [mulVec_zero] at e1
  simp only [hΦ, hE0, mulVec_zero, mul_one] at mvPowerSeriesConstantCoeff_4
  have hMaxEqLeTrans_3 : expInProof_2 M τ 0 c₁ ≠ 0 := hc₁
  have key : (h 0 ^ 2 - d) * expInProof_2 M τ 0 c₁ ^ 2 = 0 := by
    linear_combination mvPowerSeriesConstantCoeff_4 -
      (expInProof_2 M (matrixInProof_64 γ τ) 0 c₁ + h 0 * expInProof_2 M τ 0 c₁) * e1
  rcases mul_eq_zero.mp key with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') hMaxEqLeTrans_3

end Arithmetic.AbelianHeights

