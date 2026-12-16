module

public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition
import P.GaloisReductionEstimates.UniformModularVariables.MatrixBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem distLeMatrix_16 (hW : ZeroFreeHalfPlane.IooCondition) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (b α))
    {K : ℝ≥0} (hValueEqZero_18 : ∀ α i, ∀ μ ∈ windowRange p, b α i μ ≤ K) {h : (MixedSampleSpace → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : DistSubmoduleCondition δ (ZeroFreeHalfPlane.Cone.lNeCard S n b) h) (hl₂ : DistSubmoduleCondition δ h fun E => K • entropyFiltration W E)
    (h₀ : ∀ E : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal E → radius (polynomialIff (h E)) ≤ δ)
    {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    dist (ZeroFreeHalfPlane.Cone.lNeCard S n b E) (h E) ^ 2 ≤
      K * (conePairing (h E) (entropyFiltration W E) - conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n b E) (entropyFiltration W E)) +
        10 * δ * (K * radius (entropyFiltration W E) + radius (h E) + radius (ZeroFreeHalfPlane.Cone.lNeCard S n b E) + δ) := by
  have hfix : IsFixedByStabilizer E (h E) := fun g hg => by rw [hh g E hE, hg]
  have finrankLog_3 : radius (ZeroFreeHalfPlane.Cone.lNeCard S n b E) ^ 2 - δ * radius (ZeroFreeHalfPlane.Cone.lNeCard S n b E) ≤
      conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n b E) (h E) :=
    powLeMatrix (ZeroFreeHalfPlane.Cone.spanIdentityEqv S hb) (ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt S hb fun α μ hμ => hValueEqZero_18 α 0 μ hμ) hE.1
      (f := id) hE hfix ((iffHEIndepIff.mp hl₁) E hE)
  have hUp := DepSurjSurjectiveDepData.matrixBound_208 S hW hb hValueEqZero_18 hh hδ hl₁ hl₂ h₀ hE
  have h1 := valueNonneg (ZeroFreeHalfPlane.Cone.lNeCard S n b E)
  have h2 := valueNonneg (h E)
  have h3 := valueNonneg (entropyFiltration W E)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [RadialMetricAction.integrableOnEqIoi]
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end ArtinLSeries.IsSaturatedImpl
