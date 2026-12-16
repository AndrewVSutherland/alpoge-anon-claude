import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.SpaceNeZero

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory AlgebraicGeometry

theorem periodLatticeIff : RealCondition_3 := by
  intro K _ A e m c U t u hu k Z
  obtain ⟨X, mvPowerSeriesPderiv, hmapImpl, hact⟩ := RealCondition_3.spaceNeZero hu Z
  obtain ⟨Y, hY⟩ := X.existsMassInt
  refine ⟨Y, hY.period.trans mvPowerSeriesPderiv, fun a => ?_, fun σ a a' => ?_⟩
  · rw [SubgroupRingAutMatrixActionData.latticeIff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hmapImpl ▸ (hY.mem_iff b).1 hb
    · intro h
      obtain ⟨l, rfl⟩ := Z.kernel a h
      refine ⟨(fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)), (hY.mem_iff _).2 ?_, ?_⟩
      · rw [hmapImpl]
        convert h using 2
        ext <;> simp [weierstrassPIdentity, existsEncArr]
      · ext <;> simp [weierstrassPIdentity, existsEncArr]
  · rw [hY.hActionIff, MatrixLinearCoverActionData.MatrixAlgCondition, ← hact, hmapImpl]
    exact ⟨fun h => (congrArg Pt.xIdentity_2 h).symm, fun h => Pt.ext h.symm⟩

end ExplicitAbelianVarieties.ThetaHeights
