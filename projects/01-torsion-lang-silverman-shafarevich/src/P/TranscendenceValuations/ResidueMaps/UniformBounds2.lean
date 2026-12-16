import P.TranscendenceValuations.ResidueMaps.SubmoduleConditionUniformBounds
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.ResidueMaps.Image2MulLinearIndependentOption
import P.TranscendenceValuations.ResidueMaps.IndFinBasis
import P.TranscendenceValuations.ResidueMaps.RatSec

set_option autoImplicit false
noncomputable section
namespace UniformBounds.DetPermuteExistsMaxTheory
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleIdentity_6 submoduleEqAlgebraMap)
open DynamicalSetting (AlgebraicClosureCarrier)

theorem coeffIffRange {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (h : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K) : subringPadicAlgCl AlgebraicClosureCarrier K :=
  { zeroLocusGt AlgebraicClosureCarrier K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

theorem finrankIdentity {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
    (h : subringInProof_4 z D) : frameInProof z D := ⟨h.dual, h.tb.1, h.fin, h.totalDegreeEqAeval_2⟩

theorem uniformBounds_28 (fix : UniformBounds.CharZeroIsAlgClosedCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformBounds.SubmoduleSubringCondition_3 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D mvPowerSeriesPderiv ht hD _ _ W hW m hm N ρ E V K D' h' fVImpl lt MvPolynomialCardCondition_5 ch proveClosedDistanceConstraints ld
  have := coeffIffRange mvPowerSeriesPderiv
  have := coeffIffRange h'.fg
  obtain ⟨D₀, h₀⟩ := (vEqZero AlgebraicClosureCarrier Ω mvPowerSeriesPderiv τ t ht).1.exists
  have := Module.Finite.iff_fg.2 fVImpl
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  unfold subInProof_13 subringInProof_10 at ld
  unfold IsAlgebraicSubfieldCondition subringInProof_10 at proveClosedDistanceConstraints
  unfold subringInProof_10
  filter_upwards [proveClosedDistanceConstraints, ld, (evalEqPow W hW AlgebraicClosureCarrier Ω).1, (evalEqPow W hW AlgebraicClosureCarrier R).1, UniformBoundedness.RelativeReductionModP.inlInr_2.filterPrime, (indFinBasis W hW Ω R).2 τ t D₀ (finrankIdentity h₀),
    (indFinBasis W hW R R).2 _ _ D' (finrankIdentity h'), (eventually_gt_atTop (m * (N + ρ) + 1)).filter_mono (inf_le_left : filterInProof ≤ atTop),
    (evalEqPow W hW Ω R).2.2.1 _ (finite_range g)] with p c1 c2 oneMemPow powBoundInProof pp k1Impl k2Impl factorialBound evalEqSuccAbove _ C j J hC hp hJImpl
  replace c1 := c1 C j J hC hp hJImpl
  replace c2 := c2 C j J hC hp hJImpl
  obtain ⟨⟨_⟩, _, _⟩ := oneMemPow
  obtain ⟨⟨_⟩, -⟩ := powBoundInProof
  obtain ⟨E₀, f₀, -⟩ := k1Impl
  obtain ⟨Δ, f, hΔ⟩ := k2Impl
  have : IsScalarTower (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := UniformBoundedness.RelativeReductionModP.inlInr_2.surjectiveSubmodule _ c
    rw [← submoduleEqAlgebraMap, ← submoduleEqAlgebraMap, ← submoduleEqAlgebraMap, ← IsScalarTower.algebraMap_apply]
  have ez : submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y =
      Sum.elim (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) ∘ submoduleInProof_2 (W Ω p) ∘ t) (submoduleInProof_2 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact submoduleEqAlgebraMap _
    · rfl
  rw [ez] at f hC
  have eVImpl : grpOver (W Ω p) (W R p) V = span _ (range (submoduleInProof_2 (W R p) ∘ g)) :=
    (congrArg (grpOver (W Ω p) (W R p)) hg.symm).trans (evalEqSuccAbove.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hj : N + ρ < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have h1 : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left j (by omega)
  have submoduleInProof_8 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → submoduleInProof_2 _ a * submoduleInProof_2 _ b ∈ grpOver (W Ω p) (W R p) U :=
    fun p q h => subset_span ⟨_, h, submoduleIdentity_6 p q⟩
  refine fix p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) τ κ _ _ E₀ Δ C pp f₀ f hC (grpOver _ _ E) (grpOver _ _ V) (fun i => grpOver _ _ (K i)) ρ J
    ?_ ?_ (by omega) (span_mono (image_mono MvPolynomialCardCondition_5)) (fun i hi v hvImpl η hη => ?_) c1 c2
  · rw [eVImpl]
    exact fg_span (finite_range _)
  · rw [eVImpl]
    exact ((finrank_range_le_card (submoduleInProof_2 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt
  · obtain ⟨v, v1, v2, rfl⟩ := ((evalEqPow W hW Ω R).2.1 p _ _).1 hvImpl
    obtain ⟨η, e1, e2, rfl⟩ := ((evalEqPow W hW Ω R).2.1 p _ _).1 hη
    obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
    refine ⟨submoduleInProof_8 v2 e2 a1, fun a => ?_⟩
    beta_reduce
    rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
    exact ⟨submoduleInProof_8 (hΔ _ v v2).1 e2 (a2 a).1, submoduleInProof_8 v2 (hΔ _ η e2).1 (a2 a).2⟩

end UniformBounds.DetPermuteExistsMaxTheory
