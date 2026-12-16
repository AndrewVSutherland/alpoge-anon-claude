import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjEncode

noncomputable section
namespace Arithmetic.EffectiveFormImpl.IffTranscendentalAdjoinImageTheory
open FunctionFieldCurves

section
variable {E R₁ R₂ : Type} [Field E] [Field R₁] [Field R₂] [Algebra R₁ E] [Algebra R₂ E]

def mvPolynomialIdentity_12 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) : R₁ →+* R₂ where
  toFun a := (h a).choose
  map_one' := (algebraMap R₂ E).injective (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' a b := (algebraMap R₂ E).injective (((h (a * b)).choose_spec).trans ((map_mul _ a b).trans (by
    rw [map_mul, (h a).choose_spec, (h b).choose_spec])))
  map_zero' := (algebraMap R₂ E).injective (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' a b := (algebraMap R₂ E).injective (((h (a + b)).choose_spec).trans ((map_add _ a b).trans (by
    rw [map_add, (h a).choose_spec, (h b).choose_spec])))

theorem algebraMapIdentity_620 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) (a : R₁) :
    algebraMap R₂ E (mvPolynomialIdentity_12 h a) = algebraMap R₁ E a := (h a).choose_spec

theorem isAlgebraicAdjoin_3 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map (mvPolynomialIdentity_12 h), (Polynomial.map_ne_zero_iff (mvPolynomialIdentity_12 h).injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at he
  have hc : (algebraMap R₂ E).comp (mvPolynomialIdentity_12 h) = algebraMap R₁ E := RingHom.ext fun a => algebraMapIdentity_620 h a
  rw [hc]
  exact he

theorem transcendentalInProof_68 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : Transcendental R₂ x) : Transcendental R₁ x := fun ha => hx (isAlgebraicAdjoin_3 h ha)

end

end IffTranscendentalAdjoinImageTheory

open IffTranscendentalAdjoinImageTheory in
theorem arithmeticAllDegreesForm_17 : ArithmeticCondition_30 := by
  intro γ τ hτ
  set F := IntermediateField.adjoin ℚ (Set.range γ) with hF
  have hind : AlgebraicIndepOn F id ({τ} : Set ℂ) := algebraicIndependent_unique_type_iff.2 hτ
  obtain ⟨B, hBBound_12, hB⟩ := exists_isTranscendenceBasis_superset hind
  have hTranscendental : τ ∈ B := hBBound_12 rfl
  set S0 : Set ℂ := ((↑) : B → ℂ) '' {(⟨τ, hTranscendental⟩ : B)}ᶜ with hS0
  have hTraceIntermediateField : Transcendental (Algebra.adjoin F S0) τ :=
    ((AlgebraicIndependent.iff_transcendental_adjoin_image (⟨τ, hTranscendental⟩ : B)).1 hB.1).2
  have hTrdegIdentity : Transcendental (IntermediateField.adjoin F S0) τ :=
    IntermediateField.transcendental_adjoin_iff.2 hTraceIntermediateField
  set K' : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range γ ∪ S0) with hK'
  have tagInProof_11 : ∀ x ∈ F, x ∈ K' := fun x hx =>
    IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left hx
  have hIntermediateFieldIdentity_28 : ∀ x ∈ S0, x ∈ K' := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  have hIntermediateFieldEqBy_11 : ∀ x ∈ K', x ∈ IntermediateField.adjoin F S0 := by
    intro x hx
    have : K' ≤ (IntermediateField.adjoin F S0).restrictScalars ℚ := by
      rw [hK', IntermediateField.adjoin_le_iff]
      rintro y (⟨i, rfl⟩ | hy)
      · exact (IntermediateField.adjoin F S0).algebraMap_mem
          (⟨γ i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)
      · exact IntermediateField.subset_adjoin F S0 hy
    exact this hx
  have hZModEqTrace : Transcendental K' τ := transcendentalInProof_68 (R₂ := IntermediateField.adjoin F S0)
    (fun (a : K') => ⟨⟨(a : ℂ), hIntermediateFieldEqBy_11 a a.2⟩, rfl⟩) hTrdegIdentity
  set hLNonneg := algebraicClosure K' ℂ with hL0Impl
  have hTranscendentalEqRestrictScalars : Transcendental hLNonneg τ := fun ha => hZModEqTrace (ha.restrictScalars K')
  have hAlgebraMapMemIdentity_3 : ∀ x ∈ K', x ∈ hLNonneg := fun x hx => hLNonneg.algebraMap_mem (⟨x, hx⟩ : K')
  let L : Subfield ℂ := hLNonneg.toSubfield
  have hL : ∀ x, x ∈ L ↔ x ∈ hLNonneg := fun x => Iff.rfl
  have hIsAlgClosedEqAlgebraicClosure : IsAlgClosed hLNonneg := (algebraicClosure.isAlgClosure K' ℂ).isAlgClosed
  refine ⟨L, ⟨?_, ?_, inferInstance, ?_, ?_⟩, fun i => (hL _).2 (hAlgebraMapMemIdentity_3 _ (tagInProof_11 _
    (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)))⟩
  · exact (RingHom.charZero_iff (algebraMap L ℂ).injective).2 inferInstance
  · exact hIsAlgClosedEqAlgebraicClosure
  · exact transcendentalInProof_68 (R₂ := hLNonneg) (fun (a : L) => ⟨⟨(a : ℂ), (hL _).1 a.2⟩, rfl⟩) hTranscendentalEqRestrictScalars
  ·
    have halg := hB.isAlgebraic_field
    refine ⟨fun x => isAlgebraicAdjoin_3 (R₁ := IntermediateField.adjoin F (Set.range ((↑) : B → ℂ)))
      (fun (a : IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))) => ⟨⟨(a : ℂ), ?_⟩, rfl⟩)
      (halg.isAlgebraic x)⟩
    have hmem : ∀ y ∈ L, y ∈ IntermediateField.adjoin L {τ} := fun y hy =>
      (IntermediateField.adjoin L {τ}).algebraMap_mem (⟨y, hy⟩ : L)
    have hsub : (IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))).toSubfield ≤
        (IntermediateField.adjoin L {τ}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | ⟨b, rfl⟩)
      · exact hmem _ ((hL _).2 (hAlgebraMapMemIdentity_3 _ (tagInProof_11 _ c.2)))
      · by_cases hb : (b : ℂ) = τ
        · rw [hb]
          exact IntermediateField.mem_adjoin_simple_self L τ
        · refine hmem _ ((hL _).2 (hAlgebraMapMemIdentity_3 _ (hIntermediateFieldIdentity_28 _ ⟨b, ?_, rfl⟩)))
          intro hb'
          exact hb (congrArg Subtype.val (Set.mem_singleton_iff.1 hb'))
    exact hsub a.2

end Arithmetic.EffectiveFormImpl
