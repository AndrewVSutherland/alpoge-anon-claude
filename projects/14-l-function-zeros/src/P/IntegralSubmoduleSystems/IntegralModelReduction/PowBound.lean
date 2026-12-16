module
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem matrixBound_110 {x F : L2Filtration 𝔏} (hx : x.firstMoment = 0) (hF : F.firstMoment = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.isUnitIffEval (a • F)) ≤
      a * (ρ * radius F ^ 2 + conePairing x F + radius x ^ 2 / (2 * ρ)) := by
  have hm := v.totalRank_eq_one
  have hLamBound_4 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have toExtInProof_19 : (x ⊞₂ ρ • F).firstMoment = 0 := by
    rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, hx, hF]; simp
  have haM : (a • F).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hF]; simp
  have hb := (le_abs_self _).trans (v.distBound_13 (x ⊞₂ ρ • F) (v.isUnitIffEval (a • F)))
  rw [v.distIdentity_5] at hb
  set Y := radius (x ⊞₂ ρ • F).shiftByNegFirstMoment with hAlgebraMapEqAeval
  set N := radius (a • F).shiftByNegFirstMoment with hXIdentity_2
  have hY0Impl : 0 ≤ Y := valueNonneg _
  have inlInr : 0 ≤ N := valueNonneg _
  have hF0 : 0 ≤ radius F := valueNonneg _
  have hOneIdentity_12 : Y ^ 2 = radius x ^ 2 + (ρ : ℝ) ^ 2 * radius F ^ 2 + 2 * ρ * conePairing x F := by
    rw [hAlgebraMapEqAeval, L2Filtration.powIdentity_3 hm, toExtInProof_19, powEqMatrix, valuationIdentity_3, matrixIdentity_2]; ring
  have hN2 : N ^ 2 = ((a : ℝ) * radius F) ^ 2 := by
    rw [hXIdentity_2, L2Filtration.powIdentity_3 hm, haM, valuationIdentity_3]; ring
  have haF : 0 ≤ (a : ℝ) * radius F := mul_nonneg a.2 hF0
  have hN : N = a * radius F := by
    nlinarith [sq_nonneg (N - a * radius F), sq_nonneg (N + a * radius F)]
  have key : Y * radius F ≤ Y ^ 2 / (2 * ρ) + ρ * radius F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * radius F), hLamBound_4]
  have heq : Y ^ 2 / (2 * ρ) + ρ * radius F ^ 2 / 2 = ρ * radius F ^ 2 + conePairing x F + radius x ^ 2 / (2 * ρ) := by
    rw [hOneIdentity_12]; field_simp; ring
  calc v.b (x ⊞₂ ρ • F) (v.isUnitIffEval (a • F)) ≤ Y * N := hb
    _ = a * (Y * radius F) := by rw [hN]; ring
    _ ≤ a * (Y ^ 2 / (2 * ρ) + ρ * radius F ^ 2 / 2) := mul_le_mul_of_nonneg_left key a.2
    _ = _ := by rw [heq]

theorem powBoundInProof_235 {F : L2Filtration 𝔏} (hF : F.firstMoment = 0) (ρ a : ℝ≥0) :
    a * ρ * radius F ^ 2 ≤ v.b (ρ • F) (v.isUnitIffEval (a • F)) := by
  have hm := v.totalRank_eq_one
  have h := (v.matrixEqDist (ρ • F) (a • F)).1
  rw [L2Filtration.matrixIdentity_23 hm, matrixIdentity_9, matrixEqPow, L2Filtration.mulIdentity_2, L2Filtration.mulIdentity_2, hF] at h
  nlinarith [h]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
