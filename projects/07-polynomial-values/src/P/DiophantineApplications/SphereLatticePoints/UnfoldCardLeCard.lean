module
public import P.DiophantineApplications.SphereLatticePoints.EtaleCoordinates

@[expose] public section

namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory

theorem unfoldCardLeCard : ArithmeticCondition_285 := by
  intro I I' s c h
  unfold piFinsetFilter
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Fintype.piFinset_subset _ _ fun _ => h))

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
