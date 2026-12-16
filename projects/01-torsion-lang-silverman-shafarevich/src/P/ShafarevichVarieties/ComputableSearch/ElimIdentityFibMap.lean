import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.Gen

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl
open Filter hiding map

namespace ProjectiveVarieties.E
theorem elimIdentityFibMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → ValuationSubringCondition_7 → CharZeroIntermediateFieldCondition_29 → ProjectiveVarietiesCondition_15 → CharZeroValuationSubringCondition_4 → SubMonotoneRelRelMapData InrGtCondition_3 := by
  rintro o elimIdentity_3 gi valuationLtIsAlgebraic algebraMapIdentity_3 tr fib ⟨s, N, n, d, a, b, e, T, G, y, g₀⟩
  by_cases h : ∀ e, IsHomogeneousSubalgebraCondition n d a b e G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ u => (hk (u k le_rfl)).elim⟩
  by_cases differentiableOnIdentity : 0 < a ∧ 0 < b
  swap
  · exact ⟨0, fun _ u => (differentiableOnIdentity u).elim⟩
  by_cases gc : CoeffMatrixCondition (existsNeZeroInjective y) (N - (n + 1)) e (inrGt_2 G)
  swap
  · exact ⟨0, fun _ _ _ u => (gc u).elim⟩
  have aMemIntermediateField := (gi s N n d a b G (h 0).2.1).2 h
  obtain ⟨K, _, _, _, z, rfl, top⟩ := derivativeEqSubmodule.gen y
  have en : ∀ S : Set K, 0 ∈ S → Set.range z ⊆ S → existsNeZeroInjective (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' S := by
    rintro S s0 l _ (rfl | ⟨i, rfl⟩)
    · exact ⟨0, s0, map_zero _⟩
    · exact ⟨z i, l ⟨i, rfl⟩, rfl⟩
  obtain ⟨F, isHomogeneousIdentity⟩ : ∃ F : LieSubmoduleSubmoduleCondition_2 s N K, map (algebraMap K ℂ) F = inrGt_2 G := by
    choose c _ hc using fun α => en Set.univ trivial (Set.subset_univ _) (gc.1 α)
    refine ⟨∑ α ∈ (inrGt_2 G).support, monomial α (c α), ?_⟩
    simp only [map_sum, map_monomial, hc]
    exact (as_sum _).symm
  suffices ∀ᶠ k in atTop, ∀ E, ∃ p ≤ k, ∃ τ : Fin p → ℂ, EffectiveFormInjectiveCondition_2 E k (algebraMap K ℂ ∘ z) τ ∧ MatrixAlgCondition k (inrGt_2 G) (algebraMap K ℂ ∘ z) τ from
    this.exists.imp fun k u E _ _ _ => u E
  rw [← isHomogeneousIdentity] at aMemIntermediateField gc ⊢
  have g0Impl := ((o.globalInProof s N n d a b K F).2 ℂ _).1 aMemIntermediateField
  obtain ⟨p, m, τ, π, g, algebraicIndependentElim, pairIdentity, ga, fr⟩ := fib s N n d a b K F {Set.range z} differentiableOnIdentity.1 differentiableOnIdentity.2 g0Impl (Set.finite_singleton _) fun T t O _ l => by
    subst t
    exact ⟨F, 1, (valuationLtIsAlgebraic s N _ d e K ℂ _ F g0Impl.valueEqZero_17).2 O _ (en O (zero_mem O) l) gc, (o.aevalInProof s N _ _).1.symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ := ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e1 : aevalInProof (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (aevalInProof g.val (map (algebraMap K _) F)) := by
    rw [((o.aevalInProof s N _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((elimIdentity_3.sized _ ℂ (algebraMap K ℂ ∘ z) _).2 (derivativeEqSubmodule.vanishingIdealIff (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ derivativeEqSubmodule.zModIff (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (derivativeEqSubmodule.fin _)).2 (Set.forall_mem_range (p := fun c => ∀ᶠ b in atTop, AlgImpl b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
    ((elimIdentity_3.sized _ ℂ (algebraMap K ℂ ∘ τ) _).2 (derivativeEqSubmodule.vanishingIdealIff ψ (fun a => hψ ▸ derivativeEqSubmodule.zModIff ψ a.2) (ga α))).1)
  filter_upwards [eventually_ge_atTop p, algebraMapIdentity_3 _ K p m z τ π top algebraicIndependentElim pairIdentity fun O o => by simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O o,
    a1, a2] with k l c u v E
  exact ⟨p, l, _, (tr _ K ℂ _ E k p z _).2 ⟨τ, rfl, c E⟩, g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e1, coeff_map]; exact v _ ⟨α, rfl⟩⟩
end ProjectiveVarieties.E
