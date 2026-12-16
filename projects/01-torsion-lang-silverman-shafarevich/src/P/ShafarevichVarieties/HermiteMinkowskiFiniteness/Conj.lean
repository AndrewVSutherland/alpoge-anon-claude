import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.RootSetMinpoly
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem R2Impl.conj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : Set K} {y : Ω} (h : ValuationSubringIdealCondition T y) (ρ : Ω ≃ₐ[K] Ω) : ValuationSubringIdealCondition T (ρ y) := fun O m σ i => by
  have := congrArg ρ (h _ (fun t q => ValuationSubring.mem_comap.2 (Set.mem_of_eq_of_mem (ρ.commutes t) (m t q))) _ (R2Impl.cjImpl O i ρ))
  simpa using this

theorem intermediateFieldAdjoinMap : CharZeroIsAlgClosureCondition_4 → PlaceSubmoduleCondition := by
  intro ilImpl K Ω _ _ _ _ _ T s h
  have u : ∀ y ∈ IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω), ValuationSubringIdealCondition T y := fun y m O t σ i => R2Impl.rangeIdentity_2 (fun z q => by
    obtain ⟨y, m, ρ, rfl⟩ := R2Impl.rtImpl s q
    exact R2Impl.conj (h y m) ρ O t σ i) m
  refine ⟨_, rfl, R2Impl.fderivIdentity_3 s, R2Impl.overSpec s, R2Impl.finrankLeMinpoly s, u, ?_⟩
  generalize IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) = M at u
  intro O t σ i
  have := R2Impl.isAlgClosedIsLocalRing M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨O', σ', rfl, i', e⟩ := ilImpl K M Ω O σ i
  exact AlgEquiv.ext fun x => Subtype.ext ((e x).symm.trans (u x x.2 O' t σ' i'))
end SmoothHypersurfaces
