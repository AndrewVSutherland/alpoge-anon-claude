import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TaylorEmbeddings.LogLeFinrank
import P.TranscendenceValuations.TaylorEmbeddings.OrderEqTopIffFieldRange
set_option autoImplicit false

noncomputable section
namespace UniformPoints.IsTranscendenceBasisNotGeTheory.C
open UniformBounds MvPowerSeries

theorem linearIndependentInProof (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (aevalIdentity_6 : UniformBounds.AlgebrCondition) (valuationBound_4 : UniformBounds.UniformBoundsCondition_4) : UniformPoints.C.TrdegSubmoduleCondition_3 := by
  intro k K _ _ _ _ hg n t D τ U T fg b cp E q hq i p
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans hq)
  have hz := hs.comp_equiv e.symm
  have submoduleZMod := spanInProof_6 (K := K) T.fg hz
  obtain ⟨D', f, -⟩ := (vEqZero k E submoduleZMod (Fin q) _ hz).1
  obtain ⟨τ', T'⟩ := (aevalIdentity_6.1 k E submoduleZMod (Fin q) _ D' f).1
  refine logLeFinrank τ' T'.const (fg.pow i) (fun m u c => (aevalIdentity_6.2 k E K T.fg hg q _ D' τ' U T' fg m u c).1) ?_
  rintro _ ⟨m, u, c, hu, rfl⟩ s0
  have zMod_11 : (freeAlgebraLePow τ' u c).order = (freeAlgebraLePow τ u fun i => algebraMap E K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (ForallMemRangeFinParamTheory.orderIffAlgebraMap valuationBound_4 T T' u c).trans (ForallMemRangeFinParamTheory.orderIffAlgebraMap valuationBound_4 T T u _).symm
  exact zMod_11 ▸ cp i p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (zMod_11.trans (order_eq_top_iff.2 h)))
end UniformPoints.IsTranscendenceBasisNotGeTheory.C
