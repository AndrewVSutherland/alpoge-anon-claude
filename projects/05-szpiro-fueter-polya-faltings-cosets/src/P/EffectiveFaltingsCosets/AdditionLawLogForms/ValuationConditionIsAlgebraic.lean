module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.SpecialisesEqOne
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.ElimGtAlgebraMap
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HomogeneousEqPointSubmodule
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.IntermediateField

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm GConditionCondition LogForms

theorem valuationConditionIsAlgebraic : GConditionCondition := by
  intro G G' hJImpl hT errInProof_16 S g θ hS K₀ _ _ _ _ Z finiteIndexInProof_14 ζ T₀ hZImpl hZu L _ _ _ _ δ o b T hδ
  classical
  have hG : ValuationCondition G := hJImpl.1
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l) :=
    fun l => isAlgebraicIntermediateField hδ.2.2.1 (hδ.2.2.2 l)
  obtain ⟨Ω, _, _, _, _, _, i₀, i₁, pointSubmodule, t, hxh, hxo, pointSubmodule_4, pointSubmodule_5, hTInclusion, hcard, hviImpl, hva, hyi⟩ :=
    homogeneousEqPointSubmodule S Z finiteIndexInProof_14 ζ T₀ hZImpl.1 hZImpl.2.1 hZImpl.2.2.1 hZImpl.2.2.2 hZu δ o b T hδ.1 hδ.2.1 hδ.2.2.1
  obtain ⟨C, _, _, _, _, _, _, _, κ, toSubringInProof, R, hκ, hToSubringEqOne, hRb, lastInProof_6, hR, hka, hdmemInProof⟩ :=
    isFiniteMeasureEqStep S hG hT errInProof_16 hS Z finiteIndexInProof_14 ζ T₀ hZImpl δ o b T hδ i₀ i₁ pointSubmodule t hxh hxo pointSubmodule_4 pointSubmodule_5 hTInclusion hviImpl hva hyi
  have hxi : AlgebraicIndependent S.E fun s : T₀ => pointSubmodule s := hviImpl.comp Sum.inl Sum.inl_injective
  have hcardImpl : (T₀ \ t).card + T.card ≤ T₀.card := by
    rw [Finset.card_sdiff_of_subset hTInclusion]
    have := Finset.card_le_card hTInclusion
    omega
  have hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (X : S.G.Point M), (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Specialises S.E X := by
    intro M _ _ _ _ X
    have h1 := (Point.aevalEqZero_5 (E := S.E) hxh hZImpl.2.1 hxo hZImpl.1.2.1).2 pointSubmodule_5
    exact h1.trans (specialisesInProof_3 S hZu M X)
  have hle : G^[40] g ≤ G' g := (ClosedConditionDimCondition.lift (i := 0) hJImpl).le le_rfl (by norm_num)
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, κ,
    fun l => ⟨⟨(hRb l).1.trans hle, fun k => ((hRb l).2 k).mono hle⟩, lastInProof_6 l⟩, ?_⟩
  intro M _ _ _ _ X x hX hOneIdentity_24
  refine ⟨fun η y hκη specialisesInProof_16 hη hyo l => ?_, fun hM hlead => ?_⟩
  · have hspImpl := elimGtAlgebraMap S δ b T hδ.2.1 hba _ finiteIndexInProof_14 pointSubmodule hxh hxo T₀ hxi κ toSubringInProof hκ hToSubringEqOne t hka hcardImpl
      hdmemInProof M X x hX hOneIdentity_24 η y hκη specialisesInProof_16 hη hyo
    obtain ⟨Q, hQ⟩ : ∃ Q, optionEquivLeft ℤ (Fin (S.r + 1)) Q = R l := ⟨_, AlgEquiv.apply_symm_apply _ _⟩
    let f : Option (Fin (S.r + 1)) → Fin (S.r + 1) ⊕ Fin (S.r + 1) := fun o => o.elim (Sum.inr l) Sum.inl
    have logHeightLeFinrank : ∀ {K : Type} [CommRing K] (v w : Fin (S.r + 1) → K),
        (R l).eval₂ (aeval v).toRingHom (w l) = aeval (Sum.elim v w) (rename f Q) := by
      intro K _ v w
      have e : (fun o : Option (Fin (S.r + 1)) => o.elim (w l) v) = Sum.elim v w ∘ f := by
        funext o
        cases o <;> rfl
      rw [← hQ, optionEquivLeftEqAeval_4, aeval_rename, e]
    have h0 := hspImpl (MvPolynomial.map (algebraMap ℤ S.E) (rename f Q))
      (by rw [aeval_map_algebraMap, ← logHeightLeFinrank]; exact hR l)
    rw [aeval_map_algebraMap, ← logHeightLeFinrank] at h0
    exact h0
  · exact specialisesEqOne S δ _ finiteIndexInProof_14 pointSubmodule hxh hxo hZImpl.1.1 hgen κ toSubringInProof hκ hToSubringEqOne R hR hdmemInProof M X x hX hOneIdentity_24 hlead

end Corollaries.LogCotangent
