module
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog
import P.GaloisPrimeEstimates.ScaleParameters.Mono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData)

theorem uniformBoundsNonneg {submoduleSubfield_4 ofApplyExtIffEq pAImpl pB Φ yh : w.A.M.F} {R₁ fMemTop intermediateFieldPowerSeries B₁ δ E E' submoduleInProof_120 UniformBoundsImpl : ℝ}
    (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A) (hA : IsRat w.d submoduleSubfield_4 R₁ fMemTop) (hB : IsRat w.d ofApplyExtIffEq R₁ intermediateFieldPowerSeries) (hR : 1 ≤ R₁)
    (hSuppLogBound : w.d.suppLog ν submoduleSubfield_4 ≤ submoduleInProof_120) (hPolynomialIdentity_2 : w.d.suppLog ν ofApplyExtIffEq ≤ UniformBoundsImpl) (hdA : dist submoduleSubfield_4 pAImpl ≤ E) (hdB : dist ofApplyExtIffEq pB ≤ E)
    (mvPowerSeriesConstantCoeff_4 : Φ.firstMoment = 0) (hΦ : w.IsHomogeneousSubalgebraCondition Φ R₁ B₁ δ) (hd : dist ((pAImpl ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh ≤ E')
    (hy0 : yh.firstMoment = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ submoduleInProof_120 + UniformBoundsImpl + 2 * B₁ - 2 * boundedDegreeMembership ν Φ + boundedDegreeMembership ν yh + 10 ^ 6 * R₁ * Real.log (100 * R₁ / δ) +
      (2 * E + E' + 60 * δ) * suppLog_2 ν := by
  have ht := valueNonneg_25 ν
  obtain ⟨v₁, hv₁, hSmoothPullbackTripleEqBy_2, hDistTriangle_2⟩ := isRatLeSuppLog w hA mvPowerSeriesConstantCoeff_4 hΦ hδ hδ1 hR hR rfl rfl
  obtain ⟨v₂, hv₂, hSmoothPullbackTripleEqBy, hDistTriangle⟩ := isRatLeSuppLog w hB mvPowerSeriesConstantCoeff_4 hΦ hδ hδ1 hR hR rfl rfl
  have hAddIdentity_152 : w.IsHomogeneousSubalgebraCondition v₂ (2 * (R₁ + R₁ + 4)) (w.d.D v₂) 0 :=
    ⟨v₂, ⟨hv₂.fin, hv₂.mean, hv₂.range, le_rfl⟩, (dist_self v₂).le⟩
  have hS₁ : (1 : ℝ) ≤ 2 * (R₁ + R₁ + 4) := by linarith
  obtain ⟨v₃, hOneBound_7, hMean_4, hMean_5⟩ := isRatLeSuppLog w hv₁ hv₂.mean hAddIdentity_152 hδ hδ1 hS₁ hS₁ rfl rfl
  have h₁ := hDistTriangle_2 ν
  have h₂ := hDistTriangle ν
  have h₃ := hMean_5 ν
  rw [suppLogEqHeight w.d ν v₃] at h₃
  rw [suppLogEqHeight w.d ν v₂] at h₂
  have hValueNonnegIdentity : 0 ≤ w.d.D v₃ := w.d.valueNonneg_4 hOneBound_7.fin
  have hd₁ : dist v₁ (pAImpl ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := RadialMetricAction.distBound submoduleSubfield_4 Φ pAImpl Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₁ (submoduleSubfield_4 ⊞₂ Φ) (pAImpl ⊞₂ Φ)]
  have hd₂ : dist v₂ (pB ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := RadialMetricAction.distBound ofApplyExtIffEq Φ pB Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₂ (ofApplyExtIffEq ⊞₂ Φ) (pB ⊞₂ Φ)]
  have hd₃ : dist v₃ yh ≤ 2 * E + E' + 26 * δ := by
    have h12 := RadialMetricAction.distBound v₁ v₂ (pAImpl ⊞₂ Φ) (pB ⊞₂ Φ)
    linarith [dist_triangle v₃ (v₁ ⊞₂ v₂) ((pAImpl ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)),
      dist_triangle v₃ ((pAImpl ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh]
  have hb : boundedDegreeMembership ν v₃ ≤ boundedDegreeMembership ν yh + dist v₃ yh * suppLog_2 ν := by
    have := distUnfold ν v₃ yh
    linarith [le_abs_self (boundedDegreeMembership ν v₃ - boundedDegreeMembership ν yh)]
  have hb' : dist v₃ yh * suppLog_2 ν ≤ (2 * E + E' + 26 * δ) * suppLog_2 ν :=
    mul_le_mul_of_nonneg_right hd₃ ht
  set submoduleInProof_23 := Real.log (100 * R₁ / δ) with hAddLeL
  have hR₀ : 0 ≤ R₁ := by linarith
  have hLogNonneg_2 : ∀ S : ℝ, 1 ≤ S → S ≤ 28 * R₁ → 2 * S / δ ≤ 100 * R₁ / δ →
      2000 * S * Real.log (2 * S / δ) ≤ 2000 * (28 * R₁) * submoduleInProof_23 := by
    intro S hS1 hS hMulEqFieldSimp
    have hpos : 0 < 2 * S / δ := by positivity
    have hLogNonneg : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ]; linarith)
    have differentiableOnEqExp : Real.log (2 * S / δ) ≤ submoduleInProof_23 := Real.log_le_log hpos hMulEqFieldSimp
    have := mul_le_mul hS differentiableOnEqExp hLogNonneg (by linarith)
    nlinarith
  have hK₁ := hLogNonneg_2 (R₁ + R₁ + 4) (by linarith) (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hSqrtCard : (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4 : ℝ) ≤ 28 * R₁ := by linarith
  have hK₃ := hLogNonneg_2 (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4) (by linarith) hSqrtCard
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hSubmoduleEqLogNonneg : 0 ≤ submoduleInProof_23 := Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have injectiveAlgebraMap_25 : 0 ≤ R₁ * submoduleInProof_23 := mul_nonneg hR₀ hSubmoduleEqLogNonneg
  have hOneIdentity_18 : 0 ≤ δ * suppLog_2 ν := mul_nonneg hδ.le ht
  nlinarith [h₁, h₂, h₃, hValueNonnegIdentity, hb, hb', hK₁, hK₃, injectiveAlgebraMap_25, hOneIdentity_18]

end ZeroFreeHalfPlane
