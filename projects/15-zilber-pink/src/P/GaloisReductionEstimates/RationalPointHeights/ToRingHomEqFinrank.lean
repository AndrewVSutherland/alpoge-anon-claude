module
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSuppLog
public import P.GaloisReductionEstimates.RationalPointHeights.FoldrLeSuppLog
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem toRingHomEqFinrank {submoduleSubfield_4 ofApplyExtIffEq pAImpl pB Φ₁ Φ₂ : w.W.M.F} {R B B₁ δ E submoduleInProof_120 UniformBoundsImpl : ℝ} (ν : w.CharZeroInjectiveCondition)
    (hA : w.IsRat submoduleSubfield_4 R B) (hB : w.IsRat ofApplyExtIffEq R B) (hSuppLogBound : w.suppLog ν submoduleSubfield_4 ≤ submoduleInProof_120) (hPolynomialIdentity_2 : w.suppLog ν ofApplyExtIffEq ≤ UniformBoundsImpl)
    (hdA : dist submoduleSubfield_4 pAImpl ≤ E) (hdB : dist ofApplyExtIffEq pB ≤ E) (hValueEqZero_47 : Φ₁.firstMoment = 0) (hValueEqZero_48 : Φ₂.firstMoment = 0)
    (hΦ₁ : w.IsHomogeneousSubalgebraCondition Φ₁ R B₁ δ) (hΦ₂ : w.IsHomogeneousSubalgebraCondition Φ₂ R B₁ δ) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y : w.W.M.F, w.IsRat y (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.algebraMapInProof * R * Real.log (100 * R / δ)) ∧
      dist y ((pAImpl ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂) ≤ 2 * E + 30 * δ ∧
      w.suppLog ν y ≤ submoduleInProof_120 + UniformBoundsImpl + 2 * B₁ - boundedDegreeMembership ν Φ₁ - boundedDegreeMembership ν Φ₂ + 100 * w.algebraMapInProof * R * Real.log (100 * R / δ) +
        30 * δ * w.suppLog_2 ν := by
  obtain ⟨v₁, hv₁, hSmoothPullbackTripleEqBy_2, hDistTriangle_2⟩ :=
    isRatLeSuppLog w (S := R + R + 4) (E := δ + 8 * δ) hB hValueEqZero_47 hΦ₁ hδ hδ1 hR hR rfl rfl
  have hHeightIdentity_4 : w.IsHomogeneousSubalgebraCondition v₁ (2 * (R + R + 4)) (w.heightImpl v₁) 0 :=
    ⟨v₁, ⟨hv₁.fin, hv₁.mean, hv₁.range, le_rfl⟩, by simp⟩
  obtain ⟨v₂, hv₂, hSmoothPullbackTripleEqBy, hDistTriangle⟩ :=
    isRatLeSuppLog w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv₁.mean hHeightIdentity_4 hδ hδ1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, hDy⟩ :=
    isRatLeSuppLog w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv₂ hValueEqZero_48 hΦ₂ hδ hδ1
      (by linarith) hR rfl rfl
  have hc : 0 < w.algebraMapInProof := lt_of_lt_of_le (by exact_mod_cast w.cardPos) w.cardLeAlgebraMap
  set Λ := Real.log (100 * R / δ) with hΛ
  have hValueNonneg_23 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have differentiableOnEqExp : ∀ T : ℝ, 0 < T → T ≤ 100 * R → Real.log (T / δ) ≤ Λ := fun T hT hT' =>
    Real.log_le_log (div_pos hT hδ) (by gcongr)
  have h₁ : w.algebraMapInProof * (R + R + 4) * Real.log (2 * (R + R + 4) / δ) ≤ w.algebraMapInProof * (R + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (differentiableOnEqExp _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₂ : w.algebraMapInProof * (R + 2 * (R + R + 4) + 4) * Real.log (2 * (R + 2 * (R + R + 4) + 4) / δ) ≤
      w.algebraMapInProof * (R + 2 * (R + R + 4) + 4) * Λ :=
    mul_le_mul_of_nonneg_left (differentiableOnEqExp _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₃ : w.algebraMapInProof * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) *
        Real.log (2 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) / δ) ≤
      w.algebraMapInProof * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (differentiableOnEqExp _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have hK : 0 ≤ w.algebraMapInProof * Λ * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le hValueNonneg_23) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv₂.ht, hv₁.ht]
  · have e₁ := RadialMetricAction.distBound v₂ Φ₂ (pAImpl ⊞₂ (pB ⊞₂ Φ₁)) Φ₂
    have e₂ := dist_triangle v₂ (submoduleSubfield_4 ⊞₂ v₁) (pAImpl ⊞₂ (pB ⊞₂ Φ₁))
    have e₃ := RadialMetricAction.distBound submoduleSubfield_4 v₁ pAImpl (pB ⊞₂ Φ₁)
    have e₄ := dist_triangle v₁ (ofApplyExtIffEq ⊞₂ Φ₁) (pB ⊞₂ Φ₁)
    have e₅ := RadialMetricAction.distBound ofApplyExtIffEq Φ₁ pB Φ₁
    have e₆ := dist_triangle y (v₂ ⊞₂ Φ₂) ((pAImpl ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂)
    simp only [dist_self, add_zero] at e₁ e₅
    linarith
  · have hT : 0 ≤ δ * w.suppLog_2 ν := mul_nonneg hδ.le (ZeroFreeHalfPlane.Field.QuantitativeImpl.valueNonneg_25 ν)
    have hd₁ : w.suppLog ν v₁ = w.heightImpl v₁ - boundedDegreeMembership ν v₁ := rfl
    have k₁ := hDistTriangle_2 ν
    have k₂ := hDistTriangle ν
    have k₃ := hDy ν
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
