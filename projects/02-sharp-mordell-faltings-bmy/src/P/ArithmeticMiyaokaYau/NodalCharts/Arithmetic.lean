import P.ArithmeticMiyaokaYau.NodalCharts.HpropClosedCondition
import P.ArithmeticMiyaokaYau.UniformAlgebraicMaps.Filter
import P.ArithmeticMiyaokaYau.NodalCharts.DoneComputable
import P.ArithmeticMiyaokaYau.NodalCharts.TwoComputable
import P.BombieriLangHeights.SearchProcedures.Clear

namespace Arithmetic.EffectiveFormImpl

open Module NumberField SmoothCurve

theorem twoGood {A : ℕ → ℕ} (h : SmallModel A) : NumberFieldSmoothCurveCondition_49 A := fun F _ _ C S a two good ha => by
  obtain ⟨z, G, top, vanishingIdealEqIdeal, zero, le, small⟩ := h F C S two good
  refine ⟨z, G, vanishingIdealEqIdeal, ⟨top, vanishingIdealEqIdeal.ne_zero, zero, le⟩, le_trans ?_ (sqrtLeExp S ha ha)⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  simp only [AbcStatement.ht, ← Finset.sum_div, CurveReduction.conductorSize] at small
  rw [div_le_iff₀ (by positivity)] at small
  refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
  unfold bound
  ring

theorem computableGtAck_2 : Computable fun b => ack 28 (b + 5) :=
  computable₂_ack.comp (Computable.const 28) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))

end Arithmetic.EffectiveFormImpl

namespace Arithmetic.Parshin

open SectionsConesFramesSeparatesData

theorem effectiveFormFilter : ComputableNumberFieldCondition ∧ ComputableNumberFieldCondition_5 ∧ ComputableNumberFieldCondition_4 :=
  EffectiveFormImpl.filterInProof_2.rootInProof_2 EffectiveFormImpl.hGGIndepHspanHsize schemeInProof change (ToLinearMapSmulEqZModAddRightData.pushNotInProof rootIff_2.2.2.1 rootIff_2.2.2.2.1 rootIff_2.2.2.2.2) rootIffScheme
    SubElimCondition.arithmeticInProof_134 ((EffectiveFormImpl.twoGood SmoothCurve.effectiveShafarevich).monoLam EffectiveFormImpl.computableGtAck_2) _ TangentVectorBounds.localResolutionDataNeZero.1
    TangentVectorBounds.localResolutionDataNeZero.2.1

theorem rootInProof_2 : ComputableNumberFieldCondition := effectiveFormFilter.1

theorem arithmeticInProof_367 : ComputableNumberFieldCondition_5 := effectiveFormFilter.2.1

theorem arithmeticInProof_252 : ComputableNumberFieldCondition_4 := effectiveFormFilter.2.2

end Arithmetic.Parshin
