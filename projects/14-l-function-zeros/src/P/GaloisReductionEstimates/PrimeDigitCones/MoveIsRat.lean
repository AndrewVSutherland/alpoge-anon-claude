module
public import P.BoxTileEstimates.ModulusFrames.ParWidthFactorialBoundTestData
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeSqrt
import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem logInProof_121 {S S₁ δ : ℝ} (hr : ParWidthFactorialBoundTestData S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {v s : w.A.M.F} {σ : ℝ}
    (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁) (hs : IsRat w.d s (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)))
    (hsdImpl : dist s v ≤ δ) {η : ℝ} (hη : 1 / S ≤ η) (hOneBound_22 : η ≤ 1) :
    w.IsHomogeneousSubalgebraCondition (x ⊞₂ ρ • v) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  obtain ⟨h1, hPowEqBy_6, hS, hValueNonneg, hinv, hl1Impl, hMulEqFieldSimp⟩ := hr.logEqExp
  have hS₁ := hr.hPowBound_6
  have h5 := hr.powBoundInProof_120
  have hδ1 := hr.hOneBound
  have kInProof : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have hFieldSimpIdentity : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ hValueNonneg]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) hValueNonneg)).trans (by linarith)
  have hLogEqLogNonneg_26 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  set ValuationSubringOverCondition := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have hValueNonneg_81 : 0 ≤ ValuationSubringOverCondition := by positivity
  have hPowIdentity_141 : ValuationSubringOverCondition ≤ 100 * S₁ ^ 3 := by
    have : ValuationSubringOverCondition ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have hPowEqBy_144 : ρ * ValuationSubringOverCondition ≤ 100 * S₁ ^ 4 := by
    calc ρ * ValuationSubringOverCondition ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ hPowIdentity_141 hValueNonneg_81 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have hBBound_9 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have mvPolynomialInProof_11 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hValueNonneg_27 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := isRatLeDist w.bGt ω hS hη hOneBound_22 (by linarith) (by linarith) (by linarith)
    (by linarith) hValueNonneg_27 hr' (IsRat.smul w.bGt hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * ValuationSubringOverCondition = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have hL0Impl : 0 ≤ Real.log S := by linarith
    have depCondition_6 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have zModCastHom_3 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * ValuationSubringOverCondition + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul zModCastHom_3 hl1Impl (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * ValuationSubringOverCondition + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) hL0Impl
    nlinarith
  · show dist u (x ⊞₂ ρ • v) ≤ o + ρ * δ + η
    have e1 := RadialMetricAction.distBound r (ρ • s) x (ρ • v)
    rw [RadialMetricAction.distIdentity] at e1
    have e2 := mul_le_mul_of_nonneg_left hsdImpl kInProof
    have e3Impl := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • v)
    nlinarith


theorem logInProof_43 {S S₁ δ : ℝ} (hr : ParWidthFactorialBoundTestData S S₁ δ) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η) (hOneBound_22 : η ≤ 1)
    {Γ : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {x : w.A.M.F} (hx : IsFixedByStabilizer X x) (θ : ℝ≥0)
    (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2)
    {R D o : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R D o) (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η ≤ S₁)
    (hD : D ≤ S / 4) :
    w.IsHomogeneousSubalgebraCondition (aevalEqRange w.A.toGaussianGeometry θ x) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 2 * η)
      (D + S₁ ^ 6 * Real.log S) (o + θ * δ + 3 * η) := by
  obtain ⟨h1, hPowEqBy_6, hS, hValueNonneg, hinv, hl1Impl, hMulEqFieldSimp⟩ := hr.logEqExp
  have hS₁ := hr.hPowBound_6
  have h5 := hr.powBoundInProof_120
  have hδ1 := hr.hOneBound
  have hLogBound_40 := hr.logBound_7
  have hind : ResidueGeometry.Indep X (fun _ : MixedSampleSpace => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [ExportDependsOnTheory.oneIdentity_10 (A := fun ω => (fun _ : MixedSampleSpace => ()) ω = z) (fun _ => Subsingleton.elim _ _), mul_one]
    exact ExportDependsOnTheory.propextSubmoduleEq (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨B, hB, -⟩ := IsUniformLocal.rangeIdentity hX hind
  have hCutEqMin : aevalEqRange w.A.toGaussianGeometry θ x = projFixedByStabilizer X (x ⊞₂ θ • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := iocIdentity hB hx θ
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry X) ≤ σ := by
    have h2 : radius (entropyFiltration w.A.toGaussianGeometry X) ^ 2 ≤ σ ^ 2 := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, IsUniformLocal.H hX]; exact hH
    nlinarith [valueNonneg (entropyFiltration w.A.toGaussianGeometry X)]
  have hnN : radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = radius (entropyFiltration w.A.toGaussianGeometry X) := by
    have ho : B.top w.A.toGaussianGeometry ⊞₂ B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry = 0 := FamElimInrDepNilData.topInProof (W := w.A.toGaussianGeometry) B
    have e := distIdentity_4 (B.top w.A.toGaussianGeometry) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
    rw [ho] at e
    have e2 := distIdentity_4 (0 : w.A.M.F) (B.top w.A.toGaussianGeometry)
    rw [xIdentity] at e2
    rw [← e, dist_comm, e2, FamElimInrDepNilData.Is.top hB]
  have hMatrixNonneg_4 : ((PartitionPath.negativeStep ⊤ B.I).move B.g.1).IsFinitelySupportedFiltration := (submoduleCondition B.I).move B.g.2
  have hneg : B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry = w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ B.I).move B.g.1) := by
    rw [FamElimInrDepNilData.existsCharZeroIsAlgClosed, negCoordinateFiltration]
    exact moveIdentity_2 B.g (submoduleCondition B.I)
  obtain ⟨s, hs, hsdImpl, -⟩ := isRatLePrimes_2 w.bGt hMatrixNonneg_4 hσ hValueNonneg hδ1 (by
    show radius (w.A.toGaussianGeometry.F _) ≤ σ
    rw [← hneg, hnN]; exact hAddBound_16)
  rw [← hneg] at hsdImpl
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hSBound_7 : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) hPowEqBy_6) hη
  have hLogEqLogNonneg_26 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  have hValueNonneg_81 : 0 ≤ 20 * (θ : ℝ) * σ * (1 + Real.log (σ / δ)) := by positivity
  have hA1 := logInProof_121 hr h (by linarith) hD θ hθ hσ hPowIdentity_12 hs hsdImpl hSBound_7 hOneBound_22
  have hL0Impl : 0 ≤ Real.log S := by linarith
  have hLogEqBy_28 : 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
    have : 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have hsq : (2 * 10 ^ 6 : ℝ) ≤ S₁ ^ 2 := by nlinarith
      have hOrderBound : 0 ≤ S₁ ^ 4 := by positivity
      calc 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := mul_le_mul_of_nonneg_right hsq hOrderBound
        _ = S₁ ^ 6 := by ring
    exact mul_le_mul_of_nonneg_right this hL0Impl
  have hA2 := logInProof_76 hr hA1 (by linarith) (by nlinarith) hX.1 hη hOneBound_22
  rw [hCutEqMin]
  obtain ⟨u, hu, hud⟩ := hA2
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · linarith
  · have : 2 * 10 ^ 6 * S₁ ^ 4 + 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
      have h5' : 2 * 10 ^ 8 * S₁ ^ 5 + 2 * 10 ^ 6 * S₁ ^ 4 ≤ S₁ * S₁ ^ 5 := by
        have hPowEqPowLePowRight_2 : S₁ ^ 4 ≤ S₁ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
        have hLamEqZeroLe : 0 ≤ S₁ ^ 5 := by positivity
        nlinarith
      calc _ ≤ S₁ * S₁ ^ 5 := by linarith
        _ = S₁ ^ 6 := by ring
    nlinarith
  · linarith

end ArtinLSeries.FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory
