module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.IsGaloisREqTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry

theorem matrixLeMul_11 {𝔏 : Type*} [CompleteRankLattice 𝔏] {x y : L2Filtration 𝔏} {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hx : StepCondition x ρ) (hy : y.firstMoment = 0) (hc : ∀ a, conePairing y (L2Filtration.ofLatticeElement (x.step a)).shiftByNegFirstMoment ≤ c) :
    conePairing y x ≤ 2 * ρ * c := by
  have hptImpl : ∀ a, conePairing (L2Filtration.ofLatticeElement (x.step a)) y ≤ c := by
    intro a
    have h1 := hc a
    rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.matrixIdentity_26, hy, mul_zero, add_zero] at h1
    rwa [matrixIdentity]
  rw [matrixIdentity, L2Filtration.matrixIdentity_60 hρ hx.1 hx.2 y, hy, mul_zero, zero_add]
  have hle : (-ρ) ≤ ρ := by linarith
  calc ∫ a in -ρ..ρ, conePairing (L2Filtration.ofLatticeElement (x.step a)) y ≤ ∫ _a in -ρ..ρ, c :=
        intervalIntegral.integral_mono_on hle (L2Filtration.intervalIntegrableGtMatrix x y (-ρ) ρ)
          intervalIntegrable_const fun a _ => hptImpl a
    _ = 2 * ρ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end ArtinLSeries.PlaceApproximation.IsGaloisREqTheory
