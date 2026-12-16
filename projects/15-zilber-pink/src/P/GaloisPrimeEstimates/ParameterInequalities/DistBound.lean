module
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLePrimes
public import P.RationalPointApproximation.RationalPointSteps.DistBound
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distBound_46 (w : PairMemDomUpperData L) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : ArithmeticProofFramework.ResidueGeometry.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : w.W.M.F, w.RangeStepCondition y ∧ IsIntegerStepWithin y R₀ ∧ w.heightImpl y ≤ w.algebraMapInProof * (t * σ + t + 1) ∧
      dist y (t.toNNReal • entropyFiltration w.W Z) ≤ 3 ∧
      (∀ p : valuationSubringInProof L, dist (w.resInProof p y) (t.toNNReal • entropyFiltration (w.A.res p.1.P) Z) ≤ 3) ∧
      ∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P y) (t.toNNReal • entropyFiltration (w.A.res P) Z) ≤ 3 := by
  have ht0Impl : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one ht0Impl]; exact ht
  obtain ⟨y₀, hy₀, hd₀, -⟩ := isRatLePrimes w hZImpl hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, hNle, -, hD, hDistStrictBound⟩ := supportMonomialLeDist_2 w hy₀ ht
  have differentiableOnEqExp : σ / (1 / t) = σ * t := by field_simp
  rw [differentiableOnEqExp] at hNle
  have realInProof_33 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have httImpl : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht0Impl.le
  have honeImpl : t * (1 / t) = 1 := by field_simp
  have hAlgebraMapLeT : (0 : ℝ) ≤ w.algebraMapInProof := le_trans (Nat.cast_nonneg _) w.algebraMapInProof_5.finrankPos
  have htsImpl : dist (t.toNNReal • y₀) (t.toNNReal • entropyFiltration w.W Z) ≤ 1 := by
    rw [RadialMetricAction.distIdentity, httImpl]
    calc t * dist y₀ (entropyFiltration w.W Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ ht0Impl.le
      _ = 1 := honeImpl
  have pairInProof_27 : ∀ p : valuationSubringInProof L, dist (w.resInProof p z) (t.toNNReal • entropyFiltration (w.A.res p.1.P) Z) ≤ 3 := by
    intro p
    have h1 : dist (w.resInProof p z) (w.resInProof p (t.toNNReal • y₀)) ≤ 2 :=
      (ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.distBound_3 w.toSubmoduleMaskElimMaskData p z (t.toNNReal • y₀)).trans hDistStrictBound
    have hF : w.resInProof p (entropyFiltration w.W Z) = entropyFiltration (w.A.res p.1.P) Z :=
      ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.resIdentity_8 w.toSubmoduleMaskElimMaskData p _ (setoidKer hZImpl)
    have h2 : dist (w.resInProof p (t.toNNReal • y₀)) (t.toNNReal • entropyFiltration (w.A.res p.1.P) Z) ≤ 1 := by
      have hs : w.resInProof p (t.toNNReal • y₀) = t.toNNReal • w.resInProof p y₀ := DepSubalgebraEndDegreeDepData.resIdentity _ _ _
      rw [hs, ← hF, RadialMetricAction.distIdentity, httImpl]
      calc t * dist (w.resInProof p y₀) (w.resInProof p (entropyFiltration w.W Z)) ≤ t * (1 / t) :=
            mul_le_mul_of_nonneg_left ((ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.distBound_3 w.toSubmoduleMaskElimMaskData p _ _).trans hd₀) ht0Impl.le
        _ = 1 := honeImpl
    calc dist (w.resInProof p z) (t.toNNReal • entropyFiltration (w.A.res p.1.P) Z)
          ≤ dist (w.resInProof p z) (w.resInProof p (t.toNNReal • y₀)) +
            dist (w.resInProof p (t.toNNReal • y₀)) (t.toNNReal • entropyFiltration (w.A.res p.1.P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num
  refine ⟨z, hf, hN.mono realInProof_33, ?_, ?_, pairInProof_27, fun P hP => ?_⟩
  · calc w.heightImpl z ≤ t * (w.algebraMapInProof * (σ + 1)) := hD
      _ ≤ w.algebraMapInProof * (t * σ + t + 1) := by nlinarith
  · calc dist z (t.toNNReal • entropyFiltration w.W Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • entropyFiltration w.W Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add hDistStrictBound htsImpl
      _ = 3 := by norm_num
  · rw [PairMemDomUpperData.polynomialIdentityIffValuation w hP]
    exact pairInProof_27 (w.pairNode P hP)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
