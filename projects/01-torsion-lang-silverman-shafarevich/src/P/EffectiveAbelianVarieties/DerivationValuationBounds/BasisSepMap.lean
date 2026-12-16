module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm

public theorem basisSepMap : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → AlgebraMapComapCondition → ComapAlgebraMapCondition_2 → SubalgebraIsSmoothPlaceCondition := by
  intro k algebraicIndependentIdentity basis sep
  unfold SubalgebraIsSmoothPlaceCondition AlgebraMapComapCondition_2 GroundNumberFieldCondition_27
  intro _ K _ J _ s w T E M hT hE coreInProof_94 hM F _ _ g x ζ hx hζ hPowIdentity_17
  obtain ⟨w₀, hw₀⟩ := (k.dualInProof_11 K (algebraMap K _)).2.1 s
  have hvc : ∀ c : K, w.comap ζ (algebraMap K F c) = s.v (algebraMap K _ c) := by
    intro c
    rw [Valuation.comap_apply, ← RingHom.comp_apply, hζ]
    exact ((algebraicIndependentIdentity s J).2 w T hT).2.1 _
  obtain ⟨T', hSep_6, hSep_7, hSep_8⟩ := sep K J s w T E M hT hE coreInProof_94 hM F g x ζ hx hζ hPowIdentity_17
  obtain ⟨hvalImpl, -⟩ := basis K J s w T E M hT hE coreInProof_94 hM F g x ζ hx hζ hPowIdentity_17
  have heq := (w.comap ζ).isEquiv_valuation_valuationSubring
  have mvPolynomialInProof_1021 : MvPolynomialAevalCondition_9 w₀ T' (w.comap ζ).valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff, hSep_7 P, Finset.sup_le_iff]
    constructor
    · intro h d
      by_cases hd : d ∈ P.support
      · have hd' := h d hd
        rw [Valuation.comap_apply, hvc] at hd'
        exact (hw₀ _).1 hd'
      · rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    · intro h d _
      rw [Valuation.comap_apply, hvc]
      exact (hw₀ _).2 (h d)
  obtain ⟨O', hO', hchart⟩ := k.valuationSubringInProof_21 K F g w₀ (w.comap ζ).valuationSubring T' hSep_6.1
    hSep_6.2 mvPolynomialInProof_1021 (fun y => (hvalImpl y).imp fun _ hc => heq.eq_iff.1 hc) fun y hy => by
      obtain ⟨q, hq, hlt, honeImpl⟩ := (hSep_8 y).2 hy
      exact ⟨q, fun i => ⟨(hq i).2, (hq i).1⟩, heq.lt_one_iff_lt_one.1 hlt, heq.eq_one_iff_eq_one.1 honeImpl⟩
  refine ⟨O', hchart.smooth, fun y hy => ?_⟩
  have hy' : y ∈ ((w.comap ζ).valuationSubring : Set F) := hO' ▸ hy
  exact hy'

end Arithmetic.AbelianHeights.RelativeForm
