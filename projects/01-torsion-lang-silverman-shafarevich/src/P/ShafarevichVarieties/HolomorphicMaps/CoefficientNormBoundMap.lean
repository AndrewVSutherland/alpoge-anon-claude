import P.ShafarevichVarieties.HolomorphicMaps.ToPChartAt
import P.ShafarevichVarieties.HolomorphicMaps.CenterInvariant3

set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties.Hodge

theorem coefficientNormBoundMap : MatrixConditionSubmonoidSingleData → PosDefStarCondition := by
  intro h n V _ _ _ G
  exact ⟨coefficientNormImpl.bound G h.EvalEvalCondition h.G2 h.subgroupInProof_6 h.AddValuationCondition, fun τ W w W' φ u y hτ hφ hu h0 =>
    coefficientNormImpl.fderivIdentity_56 G h.A0Impl h.MvPolynomialIdealCondition h.E1Impl h.E2 hτ h.G2 hφ hu h0⟩

end ProjectiveVarieties.Hodge
