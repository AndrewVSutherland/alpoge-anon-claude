import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {V : ValuationRedRedData F S} {f : F}

theorem lIdentity_30 {D E l : L} (h : D ≠ 0 ∨ E ≠ 0) (h0 : D + l * E = 0) :
    l = -D / E := by
  rcases eq_or_ne E 0 with hE | hE
  · subst hE
    simp only [mul_zero, add_zero] at h0
    exact absurd h0 (h.resolve_right (by simp))
  · field_simp
    linear_combination h0

theorem existsCharZeroChar (hb : ValuationCharCharZeroOffDiagData L b) (hK : V.AlgebraMapSubringSelfOffDiagData b f) (P : Finset (S.endInProof × S.endInProof))
    (hP : ∀ p ∈ P, V.CoeffEvalCondition f p.1 ∧ V.CoeffEvalCondition f p.2 ∧ ∃ a ∈ V.A Ω f, V.ev p.1 a ≠ V.ev p.2 a) :
    ∃ g ∈ V.A Ω f, ∀ p ∈ P, V.ev p.1 g ≠ V.ev p.2 g := by
  have : CharZero L := hb.char
  obtain ⟨R, hR⟩ := hK.ring
  have hA : ∀ a, a ∈ V.A Ω f ↔ a ∈ R := fun a => by rw [← hR]; rfl
  induction P using Finset.induction_on with
  | empty => exact ⟨0, (hA 0).2 R.zero_mem, by simp⟩
  | insert q P hq ih =>
    obtain ⟨g, hg, hgPImpl⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨-, -, a, ha, hqa⟩ := hP q (Finset.mem_insert_self q P)
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ((insert q P).image fun p =>
      -(V.ev p.1 g - V.ev p.2 g) / (V.ev p.1 a - V.ev p.2 a))
    have hc : coeffEqSupport Ω l ∈ V.A Ω f := hK.const _ (hb.logBound_5 l)
    have hla : coeffEqSupport Ω l * a ∈ V.A Ω f := (hA _).2 (R.mul_mem ((hA _).1 hc) ((hA _).1 ha))
    have logHeightLeFinrank : ∀ β, V.CoeffEvalCondition f β → V.ev β (g + coeffEqSupport Ω l * a) = V.ev β g + l * V.ev β a := by
      intro β hβ
      rw [hK.addIdentity_16 β hβ g hg _ hla, hK.searchProcedureMvPolynomial β hβ _ hc a ha, hK.constEqC β _ l (by simp)]
    refine ⟨g + coeffEqSupport Ω l * a, (hA _).2 (R.add_mem ((hA _).1 hg) ((hA _).1 hla)), fun p hp => ?_⟩
    obtain ⟨hp1, hp2, -⟩ := hP p hp
    rw [logHeightLeFinrank _ hp1, logHeightLeFinrank _ hp2]
    intro h
    have hDE : V.ev p.1 g - V.ev p.2 g ≠ 0 ∨ V.ev p.1 a - V.ev p.2 a ≠ 0 := by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Or.inr (sub_ne_zero.2 hqa)
      · exact Or.inl (sub_ne_zero.2 (hgPImpl p hp))
    exact hl (Finset.mem_image.2
      ⟨p, hp, (lIdentity_30 hDE (by linear_combination h)).symm⟩)

theorem filterMemFilter : BirationalLiftConditionCondition := by
  intro extInProof_5 L Ω F _ _ _ _ _ _ b S V hb hV f B hf hB
  have hK := extInProof_5 L Ω F b S V hb hV f hf
  obtain ⟨g, hg, hsep⟩ := existsCharZeroChar hb hK
    ((B ×ˢ B).filter fun p => ¬V.ArithmeticOrderCarrier Ω f p.1 p.2) (by
      intro p hp
      obtain ⟨hp, hng⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      refine ⟨hB _ h1, hB _ h2, ?_⟩
      by_contra h
      exact hng ⟨hB _ h1, hB _ h2, fun a ha => by_contra fun hNeInProof => h ⟨a, ha, hNeInProof⟩⟩)
  refine ⟨g, hg, fun β hβ β' hβ' h => ?_⟩
  by_contra hng
  exact hsep (β, β') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hβ, hβ'⟩, hng⟩) h

end Arithmetic.FunctionFieldCurves.NodalReduction
