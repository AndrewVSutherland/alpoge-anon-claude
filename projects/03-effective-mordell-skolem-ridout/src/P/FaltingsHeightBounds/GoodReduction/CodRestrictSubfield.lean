module
public import P.FaltingsHeightBounds.GoodReduction.FiniteDimensionalSubsetRange
public import P.FaltingsHeightBounds.GoodReduction.HuHcardIdentity
public import P.FaltingsHeightBounds.GoodReduction.IsCompositumAlgebraMap

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace IntermediateFieldFiniteDimensional_4
open Module

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F]
  {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F}

abbrev existsLogCard (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* AlgebraicClosureCarrier) : Subfield F :=
  Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicClosureCarrier F '' Set.range a₃)

def algebraMapCodRestrict_5 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* AlgebraicClosureCarrier) : L₃ →+* existsLogCard ψ a₃ :=
  ((algebraMap AlgebraicClosureCarrier F).comp a₃).codRestrict _ fun x =>
    Subfield.subset_closure (Or.inr ⟨a₃ x, ⟨x, rfl⟩, rfl⟩)

def codRestrictSubfield (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* AlgebraicClosureCarrier) : K →+* existsLogCard ψ a₃ :=
  ψ.codRestrict _ fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

theorem algebraMapIdentity_317 {L₃ : Type} [Field L₃] (a₃ : L₃ →+* AlgebraicClosureCarrier) (x : L₃) :
    (algebraMapCodRestrict_5 ψ a₃ x : F) = algebraMap AlgebraicClosureCarrier F (a₃ x) := rfl

theorem isCompositumAlgebraMap_2 (hψ : IsCompositumAlgebraMapCondition a ψ) {L₃ : Type} [Field L₃] [Algebra L L₃]
    [FiniteDimensional L L₃] (a₃ : L₃ →+* AlgebraicClosureCarrier) (h₃ : a₃.comp (algebraMap L L₃) = a) :
    IsCompositum (algebraMap L L₃) (algebraMap L K) (algebraMapCodRestrict_5 ψ a₃) (codRestrictSubfield ψ a₃) := by
  refine Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_10.isCompositumAlgebraMap _ _
    (affineMembership hψ) ?_ ?_
  · ext l
    change algebraMap AlgebraicClosureCarrier F (a₃ (algebraMap L L₃ l)) = ψ (algebraMap L K l)
    rw [← RingHom.comp_apply a₃, h₃]
    exact (RingHom.congr_fun hψ.1 l).symm
  · refine eq_top_iff.2 ((topIdentity_66
      (Set.range ψ ∪ algebraMap AlgebraicClosureCarrier F '' Set.range a₃)).symm.le.trans (Subfield.closure_mono ?_))
    rintro z (⟨x, hx⟩ | ⟨c, ⟨y, rfl⟩, hc⟩)
    · exact Or.inr ⟨x, Subtype.ext hx⟩
    · exact Or.inl ⟨y, Subtype.ext hc⟩

theorem algebraMapIdentity_449 (hψ : IsCompositumAlgebraMapCondition a ψ) {L' K' : Type} [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* AlgebraicClosureCarrier) (hab : a'.comp b = a)
    (h₁ : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (M : IntermediateField ℚ AlgebraicClosureCarrier) [FiniteDimensional ℚ M] (haM : ∀ l, a' l ∈ M) :
    ∃ f : K' →+* existsLogCard ψ (algebraMap M AlgebraicClosureCarrier),
      f.comp (algebraMap K K') = codRestrictSubfield ψ (algebraMap M AlgebraicClosureCarrier) ∧
        IsCompositum (a'.codRestrict M haM) (algebraMap L' K')
          (algebraMapCodRestrict_5 ψ (algebraMap M AlgebraicClosureCarrier)) f := by
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  letI : Algebra L M := ((a'.codRestrict M haM).comp b).toAlgebra
  haveI : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ L M
  have h₂ :=
    isCompositumAlgebraMap_2 hψ (algebraMap M AlgebraicClosureCarrier) (RingHom.ext fun l => RingHom.congr_fun hab l)
  refine Neron.NumberFieldTopFormModelCondition.huHcardIdentity_3 (a'.codRestrict M haM) _ _ h₁ h₂ ?_
  letI : Algebra L' M := (a'.codRestrict M haM).toAlgebra
  exact Module.Finite.of_restrictScalars_finite ℚ L' M

theorem finiteDimensionalMembership (a' : L →+* AlgebraicClosureCarrier) (T : Finset AlgebraicClosureCarrier) :
    ∃ M : IntermediateField ℚ AlgebraicClosureCarrier, FiniteDimensional ℚ M ∧ (∀ l, a' l ∈ M) ∧ ∀ c ∈ T, c ∈ M := by
  let f : L →ₐ[ℚ] AlgebraicClosureCarrier := a'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange :=
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set AlgebraicClosureCarrier)) :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  exact ⟨f.fieldRange ⊔ IntermediateField.adjoin ℚ (T : Set AlgebraicClosureCarrier), inferInstance,
    fun l => le_sup_left (α := IntermediateField ℚ AlgebraicClosureCarrier) ⟨l, rfl⟩,
    fun c hc =>
      le_sup_right (α := IntermediateField ℚ AlgebraicClosureCarrier) (IntermediateField.subset_adjoin ℚ _ hc)⟩

theorem linearIndependentInProof_32 (hψ : IsCompositumAlgebraMapCondition a ψ) {L' K' : Type} [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* AlgebraicClosureCarrier)
    (hab : a'.comp b = a)
    (h₁ : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (ψ' : K' →+* F)
    (hK : ψ'.comp (algebraMap K K') = ψ)
    (hL : ψ'.comp (algebraMap L' K') = (algebraMap AlgebraicClosureCarrier F).comp a')
    {n : ℕ} {y : Fin n → K'} (hy : LinearIndependent L' y) : LinearIndependent AlgebraicClosureCarrier (ψ' ∘ y) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨M, hM, haM, hGLeM⟩ := finiteDimensionalMembership a' (Finset.univ.image g)
  obtain ⟨f, hfK, hf⟩ := algebraMapIdentity_449 hψ b a' hab h₁ M haM
  have hUnionIdentity_2 : ∀ z, (f z : F) = ψ' z := by
    intro z
    have htop :
        z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) := by
      rw [h₁.2.2]; exact Subfield.mem_top z
    refine RingHom.eqOn_field_closure (f := (existsLogCard ψ (algebraMap M AlgebraicClosureCarrier)).subtype.comp f)
      (g := ψ') ?_ htop
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · change ((f.comp (algebraMap L' K') l : existsLogCard ψ (algebraMap M AlgebraicClosureCarrier)) : F) = _
      rw [hf.1]
      exact (RingHom.congr_fun hL l).symm
    · change ((f.comp (algebraMap K K') k : existsLogCard ψ (algebraMap M AlgebraicClosureCarrier)) : F) = _
      rw [hfK]
      exact (RingHom.congr_fun hK k).symm
  have hind := hf.2.1
  have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [e₁] at hind
  letI : Algebra M (existsLogCard ψ (algebraMap M AlgebraicClosureCarrier)) := (algebraMapCodRestrict_5 ψ (algebraMap M AlgebraicClosureCarrier)).toAlgebra
  have hli := hind n y hy
  have hg' : ∑ i, algebraMap AlgebraicClosureCarrier F (g i) * ψ' (y i) = 0 := by
    simpa [Algebra.smul_def] using hg
  have h0 := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, hGLeM _ (Finset.mem_image_of_mem g
    (Finset.mem_univ i))⟩) (Subtype.ext (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      algebraMapIdentity_317, hUnionIdentity_2] using hg')) i
  exact congrArg Subtype.val h0

public theorem letIToAlgebra_11 : ArithmeticAbelianHeightsCondition_268 := by
  intro L K F _ _ _ _ _ _ a ψ hψ
  refine ⟨fun S C => finiteDimensionalSubsetRange hψ S C, ?_⟩
  intro L' _ _ b a' hab
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  refine ⟨⟨existsLogCard ψ a', inferInstance, (algebraMapCodRestrict_5 ψ a').toAlgebra, (codRestrictSubfield ψ a').toAlgebra,
    isCompositumAlgebraMap_2 hψ a' hab⟩, ?_⟩
  intro K' _ _ _ h₁
  let M : IntermediateField ℚ AlgebraicClosureCarrier := a'.toRatAlgHom.fieldRange
  haveI : FiniteDimensional ℚ M :=
    (AlgEquiv.ofInjectiveField a'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have haM : ∀ l, a' l ∈ M := fun l => ⟨l, rfl⟩
  have hMLtA : Set.range (algebraMap M AlgebraicClosureCarrier) = Set.range a' := by
    ext y
    constructor
    · rintro ⟨⟨y', l, hl⟩, rfl⟩
      exact ⟨l, hl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨a' l, haM l⟩, rfl⟩
  have hlevel : existsLogCard ψ (algebraMap M AlgebraicClosureCarrier) = existsLogCard ψ a' := by
    simp only [existsLogCard, hMLtA]
  obtain ⟨f, hfK, hf⟩ := algebraMapIdentity_449 hψ b a' hab h₁ M haM
  set ψ' : K' →+* F := (existsLogCard ψ (algebraMap M AlgebraicClosureCarrier)).subtype.comp f with hψ'
  have hK' : ψ'.comp (algebraMap K K') = ψ :=
    RingHom.ext fun k => congrArg Subtype.val (RingHom.congr_fun hfK k)
  have hL' : ψ'.comp (algebraMap L' K') = (algebraMap AlgebraicClosureCarrier F).comp a' :=
    RingHom.ext fun l => congrArg Subtype.val (RingHom.congr_fun hf.1 l)
  have hsurj : ∀ x (hx : x ∈ existsLogCard ψ (algebraMap M AlgebraicClosureCarrier)), ∃ z, f z = ⟨x, hx⟩ := by
    intro x hx
    have hmem : (⟨x, hx⟩ : existsLogCard ψ (algebraMap M AlgebraicClosureCarrier)) ∈ f.fieldRange := by
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_) (hf.2.2 ▸ Subfield.mem_top _)
      · rintro _ ⟨⟨m, l, hl⟩, rfl⟩
        refine ⟨algebraMap L' K' l, ?_⟩
        rw [← RingHom.comp_apply f, hf.1]
        exact congrArg (algebraMapCodRestrict_5 ψ (algebraMap M AlgebraicClosureCarrier)) (Subtype.ext hl)
      · rintro _ ⟨z, rfl⟩
        exact ⟨z, rfl⟩
    exact hmem
  refine ⟨ψ', ⟨hL', ?_, ?_⟩, hK', ?_⟩
  · have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
    have e₂ : (algebraMap AlgebraicClosureCarrier F).toAlgebra = ‹Algebra AlgebraicClosureCarrier F› :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [e₁, e₂]
    intro n y hy
    exact linearIndependentInProof_32 hψ b a' hab h₁ ψ' hK' hL' hy
  · refine top_unique (hψ.2.2 ▸ Subfield.closure_mono (Set.union_subset_union_right _ ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K K' k, RingHom.congr_fun hK' k⟩
  · rw [show Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicClosureCarrier F '' Set.range a') =
        existsLogCard ψ (algebraMap M AlgebraicClosureCarrier) from hlevel.symm]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (f z).2
    · intro hx
      obtain ⟨z, hz⟩ := hsurj x hx
      exact ⟨z, congrArg Subtype.val hz⟩

end IntermediateFieldFiniteDimensional_4
end Arithmetic.AbelianHeights.Dual
