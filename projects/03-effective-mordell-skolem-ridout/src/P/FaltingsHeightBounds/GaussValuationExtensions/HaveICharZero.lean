module
public import P.FaltingsHeightBounds.GaussValuationResidues.ValuationNumberFieldCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace ValuationNumberFieldCondition
open NumberField
open scoped NNReal

public theorem haveICharZero_4 : ValuationNumberFieldCondition_2 := by
  intro hclosedInProof_5 primeCharP L K F _ _ _ _ _ _ a ψ hclImpl g s v T S hvImpl hT
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier F).injective
  obtain ⟨hfin, hupImpl⟩ := primeCharP L K F a ψ hclImpl
  obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin (S ∪ Finset.univ.image T) ∅
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let b₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a₁ : L₁ →+* AlgebraicClosureCarrier := algebraMap L₁ AlgebraicClosureCarrier
  have hab₁ : a₁.comp b₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, hMemFieldRange⟩ := hupImpl L₁ b₁ a₁ hab₁
  obtain ⟨ψ₁, hIsClosedEqIsClosedOfMemIrreducible, hψ₁, hRangeIdentity_21⟩ := hMemFieldRange K₁ hK₁
  have hS₁ : ∀ z ∈ (S ∪ Finset.univ.image T : Finset F), z ∈ ψ₁.fieldRange := by
    intro z hz
    rw [hRangeIdentity_21]
    exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
      (show (L₁ : Set AlgebraicClosureCarrier) ⊆ Set.range a₁ from fun c hc => ⟨⟨c, hc⟩, rfl⟩))) (hS hz)
  choose T₁ hT₁ using fun i => RingHom.mem_fieldRange.mp (hS₁ (T i) (by simp))
  have hTT : ψ₁ ∘ T₁ = T := funext hT₁
  have hB₁ : BijectiveOfRealCondition L₁ T₁ := (hclosedInProof_5 L₁ K₁ F a₁ ψ₁ hIsClosedEqIsClosedOfMemIrreducible g 0 T₁).1.mpr (by rw [hTT]; exact hT)
  haveI : FiniteDimensional (IntermediateField.adjoin L₁ (Set.range T₁)) K₁ := hB₁.2
  let wittVector_5 := Module.finBasis (IntermediateField.adjoin L₁ (Set.range T₁)) K₁
  let bQ := Module.finBasis ℚ L₁
  let f : L₁ →+* F := (algebraMap AlgebraicClosureCarrier F).comp a₁
  let G : Finset F := Finset.univ.image (fun i => ψ₁ (T₁ i)) ∪ Finset.univ.image (fun k => ψ₁ (wittVector_5 k)) ∪
    Finset.univ.image (fun k => f (bQ k))
  obtain ⟨artinLSeries, π, hBallMembership_3, hπ, -, -, hvalImpl⟩ := hvImpl.level G
  have hByIdentity_754 : ∀ c : L₁, f c ∈ artinLSeries := by
    intro c
    rw [← bQ.sum_repr c, map_sum]
    exact sum_mem fun k _ => by
      rw [map_rat_smul]
      exact SubfieldClass.qsmul_mem artinLSeries _ (hBallMembership_3 (by simp [G]))
  have hByIdentity_803 : ∀ y : K₁, ψ₁ y ∈ artinLSeries := by
    let P : IntermediateField L₁ K₁ := (artinLSeries.comap ψ₁).toIntermediateField fun c => by
      show ψ₁ (algebraMap L₁ K₁ c) ∈ artinLSeries
      rw [← RingHom.comp_apply, hIsClosedEqIsClosedOfMemIrreducible.1]
      exact hByIdentity_754 c
    have hM : IntermediateField.adjoin L₁ (Set.range T₁) ≤ P := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hBallMembership_3 (by simp [G])
    intro y
    rw [← wittVector_5.sum_repr y, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (hM (wittVector_5.repr y k).2) (hBallMembership_3 (by simp [G]))
  let L' : IntermediateField ℚ AlgebraicClosureCarrier := L₁ ⊔ IntermediateField.adjoin ℚ {π}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {π}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
  haveI : FiniteDimensional ℚ L' := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L' := ⟨⟩
  have hLeSupLeftIdentity_2 : L₁ ≤ L' := le_sup_left
  have hLeSupRightIdentity_7 : π ∈ L' := (le_sup_right : IntermediateField.adjoin ℚ {π} ≤ L₁ ⊔ IntermediateField.adjoin ℚ {π})
    (IntermediateField.mem_adjoin_simple_self ℚ π)
  have hAlgebraMapEqBy_46 : ∀ c : L', algebraMap AlgebraicClosureCarrier F (c : AlgebraicClosureCarrier) ∈ artinLSeries := by
    let Q : IntermediateField ℚ AlgebraicClosureCarrier := (artinLSeries.comap (algebraMap AlgebraicClosureCarrier F)).toIntermediateField fun r => by
      show algebraMap AlgebraicClosureCarrier F (algebraMap ℚ AlgebraicClosureCarrier r) ∈ artinLSeries
      rw [eq_ratCast (algebraMap ℚ AlgebraicClosureCarrier) r, map_ratCast]
      exact SubfieldClass.ratCast_mem artinLSeries r
    have hQ : L' ≤ Q := sup_le (fun c hc => hByIdentity_754 ⟨c, hc⟩) (IntermediateField.adjoin_simple_le_iff.mpr hπ)
    exact fun c => hQ c.2
  let b : L →+* L' := a.codRestrict L' fun x => hLeSupLeftIdentity_2 (hra ⟨x, rfl⟩)
  let a' : L' →+* AlgebraicClosureCarrier := algebraMap L' AlgebraicClosureCarrier
  have hab : a'.comp b = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, hallImpl⟩ := hupImpl L' b a' hab
  obtain ⟨ψ', hcl', hHclHrange, hrange⟩ := hallImpl K' hK'
  refine ⟨L', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, a', ψ', hK', hab,
    hcl', hHclHrange, ?_, ?_⟩
  · intro z hz
    have h1 := hS (show z ∈ ((S ∪ Finset.univ.image T : Finset F) : Set F) by simp [Finset.mem_coe.mp hz])
    have h2 : z ∈ ψ'.fieldRange := by
      rw [hrange]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
        (show (L₁ : Set AlgebraicClosureCarrier) ⊆ Set.range a' from fun c hc => ⟨⟨c, hLeSupLeftIdentity_2 hc⟩, rfl⟩))) h1
    exact RingHom.mem_fieldRange.mp h2
  · intro x
    have hx : ψ' x ∈ artinLSeries := by
      have h1 : ψ' x ∈ ψ'.fieldRange := RingHom.mem_fieldRange.mpr ⟨x, rfl⟩
      rw [hrange] at h1
      refine (Subfield.closure_le.mpr ?_) h1
      rintro _ (⟨y, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · rw [← hψ₁]
        exact hByIdentity_803 _
      · exact hAlgebraMapEqBy_46 c
    by_cases h0 : ψ' x = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := hvalImpl _ hx h0
      refine ⟨⟨π, hLeSupRightIdentity_7⟩ ^ n, ?_⟩
      rw [hn, map_zpow₀, map_zpow₀]
      rfl

end ValuationNumberFieldCondition
end Arithmetic.AbelianHeights.Dual
