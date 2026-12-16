import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.ComputableSearch.Gen
import P.ShafarevichVarieties.EffectiveVarietyCounts.MkEqNatIffIsPrime

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B
open Filter hiding map

namespace ProjectiveVarieties.C

theorem addBoundPderivGtMap : ConductorGenConditionEffectiveData → CharZeroAlgebraicClosureCondition_2 → GeneralTypeCondition → GenIsPrimeCondition → CharZeroAdjoinCondition_7 → ProjectiveVarietiesCondition_21 → CharZeroAlgebraicClosureCondition_4 → ValuationSubringCondition_6 →
    E.SubMonotoneRelRelMapData IsHomogeneousCondition_4 := by
  rintro o fb valuationLtIsAlgebraic ii cc addBound_2 bi pderivGt ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, EvalSubalgebraConditionCondition (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, TotalDegreeEvalCondition k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ IsHomogeneousEvalCondition_6 n d a e G ∧ SubalgebraSubalgebraCondition (existsNeZeroInjective y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have smImpl := (o.shafarevichVarietiesIffRoot N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ smImpl).2 h2
  have fa : IsHomogeneousGenCondition n d 0 0 G := ⟨hG, smImpl, 0, (o.genCondition N d ℂ _ G hG n 0 0 0 hN smImpl).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := SmoothHypersurfaces.EffectiveFormImpl.derivativeEqSubmodule.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → existsNeZeroInjective (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O analyticAtInProof l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, analyticAtInProof, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := IooHasDerivAtCondition.transitionMapImpl (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := IooHasDerivAtCondition.lift (K := K)
  have f₀ := IooHasDerivAtCondition.evalEqZero_3 o.hMap_49 _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.effectiveInProof_2 N n d K _ G₀ f₀ (IooHasDerivAtCondition.degreeOfEqMinpoly o.field o.gen φ _ (by rwa [IooHasDerivAtCondition.bbImpl, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.effectiveInProof N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := IooHasDerivAtCondition.trdegEqCardinal (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.vEqZero ℂ R₂ (o.effectiveInProof N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, i1Impl, i2Impl, i3Impl, i4Impl⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (valuationLtIsAlgebraic N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  have c1 := cc _ K p m z τ π top i1Impl i2Impl fun O hO => by
    have h := i4Impl O hO
    rwa [show {u | (∀ i, z i ∈ O) ∧ SubtypeCondition (N - (n + 1)) O G₀ → O.valuation u = 1} =
      {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
        (pderivGt.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
  have c2 := bi N n d p _ K R₁ _ φ z τ (toAffinePoint _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) i3Impl
  rw [IooHasDerivAtCondition.bbImpl, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨k1Impl, k2Impl⟩, k3⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, k3, _, (addBound_2 _ K ℂ _ E k p z _).2 ⟨τ, rfl, k1Impl E⟩, k2Impl⟩⟩

end ProjectiveVarieties.C
