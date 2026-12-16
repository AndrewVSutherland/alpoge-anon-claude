import P.PadicFrobeniusMethod.WeightSupportedMatrices.PowerSeriesMvPowerSeries
import P.PadicFrobeniusMethod.WeightSupportedMatrices.HomExtOfCompEq
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubringGt
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open PureShimura.PadicFrobenius RpowAddNatCastRpowSubNatCastTheory

theorem mvPolynomialMonomial (elimBound : SubringCountableCondition) : LocMvPowerSeriesCondition := fun p e m => by
  obtain ⟨-, -, pd, -, -, -, submoduleInProof_2, -⟩ := elimBound.2 p e
  have hp : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 e.v.hp.1.one_lt
  have h0 := (inv_pos.2 (one_pos.trans p1)).trans_eq hp.symm
  have h1 := hp.trans_lt (inv_lt_one_of_one_lt₀ p1)
  refine ⟨aevalEqOptionEquivLeft e.valuationLePow_2 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => MvPowerSeriesSliceCondition.existsMvPowerSeries c) fun _ _ _ _ _ c _ _ => MvPowerSeriesSliceCondition.hom_ext_of_comp_eq c,
    optionEquivLeftEqAeval_2 e.valuationLePow_2 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => MvPowerSeriesSliceCondition.existsMvPowerSeries c) (fun _ _ _ _ _ c _ _ => MvPowerSeriesSliceCondition.hom_ext_of_comp_eq c) e.ι submoduleInProof_2,
    fun G ev evalEqZero_5 A ρ B constantZeroImpl r1 r2 d h => subringGt_3 e.valuationLePow_2 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => MvPowerSeriesSliceCondition.existsMvPowerSeries c) (fun _ _ _ _ _ c _ _ => MvPowerSeriesSliceCondition.hom_ext_of_comp_eq c)
      e.v.sumLeMul (fun _ c => MvPowerSeriesSliceCondition.isAdicCompleteMvPowerSeries c) G ev evalEqZero_5 A ρ B constantZeroImpl (by rwa [hp]) r2 d ?_⟩
  rwa [hp, Real.inv_rpow p.cast_nonneg, ← Real.rpow_neg p.cast_nonneg]
end PureShimura.PowerSeriesExpansions
