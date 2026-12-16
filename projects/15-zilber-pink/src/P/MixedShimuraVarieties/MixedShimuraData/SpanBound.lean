import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt
import P.MixedShimuraVarieties.MixedShimuraData.Subalgebra
import P.SiegelModularVarieties.UniformizingMaps.SymNatAdd

set_option autoImplicit false
namespace MixedShimura.SiegelModel.IsSymmSubCondition
open Matrix Complex

theorem spanBoundPiNormLeIffOfNonneg : IsSymmMatrixCondition_4 := fun _ _ => nEqSubalgebra
theorem spanBound : ValuationSubringVolumeCondition := fun g M => by
  obtain ⟨C, c0, h⟩ := OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition.intermediateFieldLePow g
  refine ⟨C ^ g, g, fun τ t => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_⟩
  have := h τ (1 + ∑ i, ∑ j, |SiegelModularVarieties.ofRealIdentity τ i j|) (fun i => (((c i : ℕ) : ℚ) / M : ℚ)) (le_add_of_nonneg_right (by positivity))
    (distBound_4 t.2 (by positivity) (by
      rw [Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le zero_le_one (le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => ?_))
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)))
  rw [← mul_pow]
  simpa only [OptimalSubvarieties.intermediateFieldInProof_9, SiegelModularVarieties.spanBound, SiegelModularVarieties.polynomialMvPolynomial, ofReal_ratCast] using this

end MixedShimura.SiegelModel.IsSymmSubCondition
