module

public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ValuationBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.SubmonoidMatrixSubmoduleIdealData

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RadialMetricAction

theorem nNRealEqZero {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) {k' : ℕ} (D' : BinaryForms.Data M k')
    (hk' : 2 ≤ k') {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D'.subalgebraMvPolynomial (onePointMatrix g)) :
    √(radius (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix g)) ^ 2 + D'.saturatedFiltration.limUnderCofinite D'.saturatedFiltration / (k' : ℝ) ^ 2 -
        2 * D'.saturatedFiltration.isIntegralToSubring g (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix g)) / (k' : ℝ)) = 0 := by
  have hk0Impl : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hp : onePointMatrix g ≠ 0 := by
    intro h
    apply hg
    simp only [onePointMatrix, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have h1 := BinaryForms.geOfTendstoEventuallyGtAtTopLe D' hk' hg hoff (k' : NNReal) (by simp) (by positivity) D'.saturatedFiltration
  have h3 : D'.saturatedFiltration.limUnderCofinite D'.saturatedFiltration = radius (D'.saturatedFiltration.fiber (onePointMatrix g)) ^ 2 := SaturatedFiltration.powIdentity_8 D'.saturatedFiltration hp
  have h2 : radius (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix g)) =
      (k' : ℝ)⁻¹ * radius (D'.saturatedFiltration.fiber (onePointMatrix g)) := by
    rw [valuationIdentity_3]
    simp
  rw [Real.sqrt_eq_zero']
  rw [h2]
  rw [h3] at h1 ⊢
  simp only [NNReal.coe_natCast] at h1
  set N := radius (D'.saturatedFiltration.fiber (onePointMatrix g))
  set C := D'.saturatedFiltration.isIntegralToSubring g (((k' : NNReal))⁻¹ • D'.saturatedFiltration.fiber (onePointMatrix g))
  have h4 : N ^ 2 / (k' : ℝ) ^ 2 ≤ C / k' := by
    rw [show N ^ 2 / (k' : ℝ) ^ 2 = N ^ 2 / k' / k' by ring]
    exact div_le_div_of_nonneg_right h1 hk0Impl.le
  have h5 : ((k' : ℝ)⁻¹ * N) ^ 2 = N ^ 2 / (k' : ℝ) ^ 2 := by
    field_simp
  rw [h5]
  have : 2 * C / k' = 2 * (C / k') := by ring
  rw [this]
  linarith

end ArtinLSeries.NodeInterpolation.SubmonoidMatrixSubmoduleIdealData
