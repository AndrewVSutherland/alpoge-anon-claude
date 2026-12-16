import P.MilnorWoodMethod.BranchedCoverFunctions.ContinuousOn

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.SurjOnNhdsWithinEqMapSubtypeCoeTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

omit [TopologicalSpace X] in
private theorem ncardEqCard_2 {ι : Type} {τ : ι → X} {F : Set X} (h : BijOn τ univ F) : F.ncard = Nat.card ι := by
  rw [← h.image_eq, h.injOn.ncard_image, ncard_univ]

theorem ncardIdentity_2 (hU : U.MvPolynomialEvalCondition) (hc : IsPreconnected {ξ : Space n | MvPolynomial.eval ξ U.Δ ≠ 0}) {ξ : Space n}
    (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) : (U.detLogIff ξ).ncard = U.asIdealEqP := by
  have hcont : ContinuousOn (fun ζ => (U.detLogIff ζ).ncard) {ζ : Space n | MvPolynomial.eval ζ U.Δ ≠ 0} := by
    intro ζ hζ
    obtain ⟨r, hr, σ, -, -, hσ⟩ := ballMembership_3 hU hζ
    refine (continuousAt_const.congr (f := fun _ => Nat.card (U.detLogIff ζ)) ?_).continuousWithinAt
    filter_upwards [ball_mem_nhds ζ hr] with η hη using (ncardEqCard_2 (hσ η hη)).symm
  refine le_antisymm (le_ciSup (f := fun ζ => (U.detLogIff ζ).ncard) ⟨(U.detLogIff ξ).ncard, ?_⟩ ξ) (ciSup_le ?_)
  all_goals
    have key : ∀ ζ, (U.detLogIff ζ).ncard ≤ (U.detLogIff ξ).ncard := fun ζ => by
      by_cases hζ : MvPolynomial.eval ζ U.Δ = 0
      · have : U.detLogIff ζ = ∅ := eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 (by rw [hx.2]; exact hζ)
        simp [this]
      · exact (hc.constant hcont hζ hξ).le
  · rintro _ ⟨ζ, rfl⟩
    exact key ζ
  · exact key

theorem existsEqOn_2 (hU : U.MvPolynomialEvalCondition) {O : Set (Space n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.IsOpenDifferentiableOnCondition O σ ∧ σ (U.p x) = x ∧ ∀ σ', U.IsOpenDifferentiableOnCondition O σ' → σ' (U.p x) = x → EqOn σ' σ O := by
  classical
  have := hc.contractibleSpace ⟨_, hp⟩
  have := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, hu⟩ := hU.2.2.1.existsUnique_continuousMap_lifts (A := O)
    ⟨Subtype.val, continuous_subtype_val⟩ (a₀ := ⟨_, hp⟩) (e₀ := ⟨x, hx⟩) rfl fun a => hΔ a a.2
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else x, ⟨hO, ?_, fun ξ hξ => ?_⟩, ?_, fun σ' h' e ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun a => ?_
    simp only [Function.comp_apply, domRestrict_apply, a.2, dite_true]
  · simp only [hξ, dite_true]
    exact ⟨(F _).2, congrFun hF ⟨ξ, hξ⟩⟩
  · simp only [hp, dite_true, hF0]
  · have := hu ⟨fun a => ⟨σ' a, (h'.2.2 a a.2).1⟩, (continuousOn_iff_continuous_domRestrict.1 h'.2.1).subtype_mk _⟩
      ⟨Subtype.ext e, funext fun a => (h'.2.2 a a.2).2⟩
    simp only [hξ, dite_true, ← this]
    rfl

theorem bijOnMembership (hU : U.MvPolynomialEvalCondition)
    (hd : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.detLogIff ξ).ncard = U.asIdealEqP) {O : Set (Space n)} (hO : IsOpen O)
    (hc : Convex ℝ O) (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) : ∃ σ : Fin U.asIdealEqP → Space n → X,
      (∀ i, U.IsOpenDifferentiableOnCondition O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.detLogIff ξ) := by
  obtain ⟨mvPolynomialInProof_1018, stepCondition_30, h₀⟩ : ∃ mvPolynomialInProof_1018, MvPolynomial.eval mvPolynomialInProof_1018 U.Δ ≠ 0 ∧ (O.Nonempty → mvPolynomialInProof_1018 ∈ O) := by
    rcases O.eq_empty_or_nonempty with rfl | ⟨ξ, hξ⟩
    · obtain ⟨ξ, hξ⟩ := evalNeZero hU.1
      exact ⟨ξ, hξ, fun h => absurd h not_nonempty_empty⟩
    · exact ⟨ξ, hΔ ξ hξ, fun _ => hξ⟩
  have := (hU.2.2.2 mvPolynomialInProof_1018).to_subtype
  let e : Fin U.asIdealEqP ≃ U.detLogIff mvPolynomialInProof_1018 := (Finite.equivFinOfCardEq (hd mvPolynomialInProof_1018 stepCondition_30)).symm
  rcases O.eq_empty_or_nonempty with rfl | hNeInProof
  · exact ⟨fun i _ => e i, fun i => ⟨hO, continuousOn_empty _, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  have hp : ∀ i, U.p (e i) = mvPolynomialInProof_1018 := fun i => (e i).2.2
  choose σ hσ algebraMapInProof_146 hMapMulIdentity using fun i => existsEqOn_2 hU hO hc hΔ (e i).2.1 (by rw [hp]; exact h₀ hNeInProof)
  simp only [hp] at algebraMapInProof_146 hMapMulIdentity
  refine ⟨σ, hσ, fun ξ hξ => ⟨fun i _ => (hσ i).2.2 ξ hξ, fun i _ j _ hij => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨hx, hq⟩ := (hσ i).2.2 ξ hξ
    obtain ⟨τ, -, -, hτ⟩ := existsEqOn_2 hU hO hc hΔ hx (hq.symm ▸ hξ)
    rw [hq] at hτ
    have h1 := (hτ _ (hσ i) rfl (h₀ hNeInProof)).trans (hτ _ (hσ j) hij.symm (h₀ hNeInProof)).symm
    rw [algebraMapInProof_146, algebraMapInProof_146] at h1
    exact e.injective (Subtype.ext h1)
  · have hq : U.p x = ξ := hx.2
    obtain ⟨τ, hτ, hInlEqBy, -⟩ := existsEqOn_2 hU hO hc hΔ hx.1 (hq.symm ▸ hξ)
    obtain ⟨i, hi⟩ := e.surjective ⟨τ mvPolynomialInProof_1018, hτ.2.2 mvPolynomialInProof_1018 (h₀ hNeInProof)⟩
    refine ⟨i, mem_univ _, ?_⟩
    rw [hq] at hInlEqBy
    exact (hMapMulIdentity i τ hτ (by rw [hi]) hξ).symm.trans hInlEqBy

end Arithmetic.MilnorWood.BranchedCoverAnalysis.SurjOnNhdsWithinEqMapSubtypeCoeTheory
