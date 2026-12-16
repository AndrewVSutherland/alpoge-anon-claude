import P.EffectiveHeightBounds.FormHeights.SkolemExplicit

namespace Arithmetic.Roth.Subspace

theorem skolemZerosPeriodic_explicit : SkolemZerosPeriodic skolemPeriod skolemExplicit := fun N M c u0 hc hu => by
  obtain ⟨h0, h⟩ := hRootHcardCard_2 abcStatementTower_3 arithmeticAbelianHeights_16 blockSizeExplicitConstantsForm primrecNatMul
    N M c u0 hc hu
  have h1 := ExplicitConstantsFormImpl.skolemPeriodLeSkolemExplicit N M
  unfold skolemPeriodInProof at h1
  have hB : rangeSkolemPeriod abcStatementTower_3 arithmeticAbelianHeights_16 N M ≤ skolemExplicit N M :=
    (Nat.le_add_right _ _).trans h1
  exact ⟨h0, fun k k' hk hk' => h k k' (hB.trans_lt hk) (hB.trans_lt hk')⟩

end Arithmetic.Roth.Subspace
