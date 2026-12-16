module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory

open ZeroFreeHalfPlane ArithmeticProofFramework RadialMetricAction ArtinLSeries.FamilyOperations

theorem coeffCondition_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R R' o : ℝ} (h : CoeffCondition_3 y R o)
    (hR : R ≤ R') : CoeffCondition_3 y R' o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd⟩

end ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory
