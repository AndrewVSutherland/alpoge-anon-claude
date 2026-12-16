import P.MilnorWoodMethod.BranchedCoverFunctions.BijOnMembership
import P.MilnorWoodMethod.BranchedCoverFunctions.VolumeEqZero

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace SurjOnNhdsWithinEqMapSubtypeCoeTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

theorem connectedComponentInInProof (hU : U.MvPolynomialEvalCondition) {x : X} (hx : x ∈ U.Ω) :
    SpaceMvPolynomialIsCoveringMapOnData.IsConnectedCondition ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩ := by
  have hK := connectedComponentIn_subset U.Ω x
  refine ⟨continuousDomRestrict hU.1 (fun y hy => hU.2.1 y (hK hy)) ((continuousOnInProof hU).mono hK) fun ξ hξ => ?_,
    isConnected_connectedComponentIn_iff.2 hx⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := ballMembership_3 hU hξ
  have key : ∀ i, ∀ ζ ∈ ball ξ r, ∀ ζ' ∈ ball ξ r, σ i ζ ∈ connectedComponentIn U.Ω x →
      σ i ζ' ∈ connectedComponentIn U.Ω x := fun i ζ hζ ζ' hζ' h => by
    rw [connectedComponentIn_eq h]
    refine ((convex_ball ξ r).isPreconnected.image _ (hσ i).1.2.1).subset_connectedComponentIn
      (mem_image_of_mem _ hζ) ?_ (mem_image_of_mem _ hζ')
    rintro _ ⟨z, hz, rfl⟩
    exact ((hσ i).1.2.2 z hz).1
  have := (hU.2.2.2 ξ).to_subtype
  refine ⟨{i : U.detLogIff ξ // σ i ξ ∈ connectedComponentIn U.Ω x}, inferInstance, ball ξ r, fun i => σ i, isOpen_ball,
    mem_ball_self hr, fun i => ⟨isOpen_ball, (hσ i).1.2.1, fun ζ hζ =>
      ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩⟩,
    fun i ζ hζ => (xIdentity_80 hU (hσ i).1 hζ).filter_mono (nhdsWithin_mono _ hK),
    fun ζ hζ => ⟨fun i _ => ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩,
      fun i _ j _ h => Subtype.ext ((hb ζ hζ).injOn (mem_univ _) (mem_univ _) h), fun y hy => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := (hb ζ hζ).surjOn (show y ∈ U.detLogIff ζ from ⟨hK hy.1, hy.2⟩)
  exact ⟨⟨i, key i ζ hζ ξ (mem_ball_self hr) hy.1⟩, mem_univ _, rfl⟩

end SurjOnNhdsWithinEqMapSubtypeCoeTheory

theorem replaceCharZeroMap : ArithmeticCondition_404 := by
  intro logDetEqMax n X _ U hU
  have hc : IsPreconnected {ξ : Space n | MvPolynomial.eval ξ U.Δ ≠ 0} := by
    obtain ⟨ξ, hξ⟩ := evalNeZero hU.1
    simpa using (logDetEqMax n univ _ isOpen_univ isPreconnected_univ (differentiableGtMvPolynomial U.Δ).differentiableOn
      ⟨ξ, mem_univ _, hξ⟩).2.2
  have hd := fun ξ => SurjOnNhdsWithinEqMapSubtypeCoeTheory.ncardIdentity_2 hU hc (ξ := ξ)
  refine ⟨SurjOnNhdsWithinEqMapSubtypeCoeTheory.continuousOnInProof hU, hd, fun O => SurjOnNhdsWithinEqMapSubtypeCoeTheory.bijOnMembership hU hd,
    fun O σ h ξ => SurjOnNhdsWithinEqMapSubtypeCoeTheory.xIdentity_80 hU h, SurjOnNhdsWithinEqMapSubtypeCoeTheory.differentiableOnIff hU,
    fun f => SurjOnNhdsWithinEqMapSubtypeCoeTheory.continuousOnInProof_6 hU, fun mvPowerSeriesPderiv f hf hNeInProof => ?_,
    fun x => SurjOnNhdsWithinEqMapSubtypeCoeTheory.connectedComponentInInProof hU⟩
  have h := SurjOnNhdsWithinEqMapSubtypeCoeTheory.closureInclusion_3 logDetEqMax hU mvPowerSeriesPderiv hf hNeInProof
  exact ⟨h, SurjOnNhdsWithinEqMapSubtypeCoeTheory.volumeEqZero_7 logDetEqMax hU hf h⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
