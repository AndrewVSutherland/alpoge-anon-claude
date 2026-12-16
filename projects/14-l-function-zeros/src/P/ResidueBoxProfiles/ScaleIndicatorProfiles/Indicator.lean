module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {r n : ℕ}

def indicatorInProof_6 (I : Set ℝ) (t : FinSignTypeAttributeData r) : FinSignTypeAttributeData r := fun i j => I.indicator (t i j)

theorem indicatorInProof_7 {I : Set ℝ} (hI : MeasurableSet I) {t : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) :
    MeasurableConditionCondition n (indicatorInProof_6 I t) := by
  intro i
  obtain ⟨hm, ⟨Bd, hBd⟩, hanti, hz⟩ := ht i
  refine ⟨fun m => (hm m).indicator hI, ⟨Bd, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact Set.indicator_apply_le' (fun _ => hBd m μ) (fun _ => zero_le)
  · exact Set.indicator_le_indicator (hanti m μ)
  · show I.indicator (t i m) = 0
    simp [hz m hm']

theorem measurableSetInProof_7 (a : ℝ) : MeasurableSet (artinLSeries_5 a) :=
  measurableSet_le measurable_const measurable_id

theorem measurableSetDep {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (depInProof_20 a B e) :=
  (hB.diff (measurableSetInProof_7 a)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurableSetInProof_6 {a lo : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (rangeFilterDep a lo B) :=
  ((measurableSetInProof_7 a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurableSetDep hB e)).compl

end ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory
