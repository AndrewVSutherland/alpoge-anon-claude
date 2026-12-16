import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module
open scoped NNReal Classical

private theorem valueEqZero_2 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (cl : CardInjectiveSupportMonomialPrimes)
    (P : PlaceImpl k F) : P.val 0 = 0 := (P.iffAlgebraMap cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aNeZero {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    {P : PlaceImpl k F} {a : F} (h : P.valuationIdentity a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuationEqWithZero

theorem cardFactorialAlgebraMap : ArithmeticCondition_241 := by
  intro hC hA L Ω F _ _ _ _ _ _ b S V hb hV X B f hT
  obtain ⟨powDvdIdeal, R, ⟨hreg, hap⟩, hR⟩ := hA L Ω F b S V hb hV X B f hT
  have ex : ∀ β, ∃ β', (∀ γ, γ ≠ β → (V.ArithmeticOrderCarrier Ω f β γ ↔ γ = β')) ∧ (β' ≠ β → (S.cardFactorial β ≠ 0 ∨ S.cardFactorial β' ≠ 0) ∧
      ∃ a : Ω, V.SecNilIsNilpotentSecData β β' (V.submoduleResidueField b f β) (X.x - algebraMap Ω F a)) := fun β => by
    by_cases h : V.CoeffEvalCondition f β
    · rcases powDvdIdeal β h with h | ⟨β', -, h1, h2⟩
      · exact ⟨β, fun γ hγ => ⟨h γ, fun e => absurd e hγ⟩, fun h => absurd rfl h⟩
      · exact ⟨β', fun γ hγ => by rw [h1]; simp [hγ], fun _ => h2⟩
    · exact ⟨β, fun γ hγ => ⟨fun hg => absurd hg.1 h, fun e => absurd e hγ⟩, fun h => absurd rfl h⟩
  choose o spec more using ex
  have glue : ∀ β, o β ≠ β → V.ArithmeticOrderCarrier Ω f β (o β) := fun β h => (spec β _ h).2 rfl
  have subringIdentityColIdentity : ∀ β, o (o β) = β := fun β => by
    by_cases h : o β = β
    · rw [h, h]
    · exact ((spec _ _ (Ne.symm h)).1 (arithmeticInProof_67 (glue β h))).symm
  let W : Finset S.endInProof := Finset.univ.sigma fun i => (S.X i).K.support
  have hW : ∀ γ, γ ∈ W ↔ S.cardFactorial γ ≠ 0 := fun γ => by simp [W, FintFieldAlgRedData.cardFactorial]
  have fin : {β | o β ≠ β}.Finite := (W ∪ W.image o).finite_toSet.subset fun β h => by
    rcases (more β h).1 with h | h
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ ((hW _).2 h))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, (hW _).2 h, subringIdentityColIdentity β⟩))
  have other : ∀ β, o β ≠ β → (o β).1 ≠ β.1 := fun β h e => by
    obtain ⟨a, -, ha⟩ := (more β h).2
    exact ha (by rw [e])
  let S' : FintFieldAlgRedData L := { S with topInProof := o, hTopIdentity := subringIdentityColIdentity, fin := fin, other := other }
  have nodes : ∀ β : S.endInProof, β ∈ fin.toFinset ↔ o β ≠ β := fun β => fin.mem_toFinset
  refine ⟨S', ⟨V.v, V.red, V.z⟩, ⟨hV.ext, hV.inj, hV.polynomialIdentityIdentity_2, hV.polynomialIdentityIdentity, hV.polynomialIdentityEqAlgebraMap, hV.polynomialIdentityEqZero, hV.hRedEqY,
    hV.frame⟩, ⟨hT.full, fun β hβ => glue β ((nodes β).1 hβ), ?_⟩, rfl, fun β hβ => (more β ((nodes β).1 hβ)).2⟩
  change 2 * (genusImpl Ω F + S.n) ≤ 2 * ∑ i, genusImpl L (S.K i) + fin.toFinset.card + 2
  have h1 : ∑ β ∈ R, ((V.subgroupEquivEval Ω f β : ℤ) - 1) ≤ (R.filter fun β => o β ≠ β).card := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun β _ => ?_
    have : V.subgroupEquivEval Ω f β ≤ ({β, o β} : Finset S.endInProof).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun γ hγ => ?_) (Finset.finite_toSet _)
      by_cases h : γ = β
      · simp [h]
      · simp [(spec β γ h).1 hγ]
    by_cases h : o β = β
    · rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this
      rw [if_neg (not_not.2 h)]
      omega
    · have := this.trans Finset.card_le_two
      rw [if_pos h]
      omega
  have h2 : (R.filter fun β => o β ≠ β).card + (R.filter fun β => o β ≠ β).card ≤ fin.toFinset.card := by
    nth_rewrite 2 [← Finset.card_image_of_injective _ (Function.LeftInverse.injective subringIdentityColIdentity)]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun γ h h' => ?_)]
    · refine Finset.card_le_card fun γ hγ => (nodes γ).2 ?_
      rcases Finset.mem_union.1 hγ with h | h
      · exact (Finset.mem_filter.1 h).2
      · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
        rw [subringIdentityColIdentity]
        exact (Finset.mem_filter.1 hβ).2.symm
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h'
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hβ
      exact h4 (hap _ h3 _ (Finset.mem_filter.1 h).1 (glue β h4)).symm
  rw [← Nat.cast_sum] at hR
  omega

end Arithmetic.FunctionFieldCurves.NodalReduction
