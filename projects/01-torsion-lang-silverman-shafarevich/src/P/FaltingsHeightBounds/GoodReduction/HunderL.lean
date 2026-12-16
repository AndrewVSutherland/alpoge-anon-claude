module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubring
public import P.FaltingsHeightBounds.GoodReduction.KL
public import P.FaltingsHeightBounds.GoodReduction.HuHcardIdentity
public import P.FaltingsHeightBounds.GoodReduction.IsCompositumAlgebraMap

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
open NumberField IsDedekindDomain Module

private lemma asIdealIdentity_7 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B)) (h : IsAbovePlace v Q) :
    Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

theorem hunderL_2 : NumberFieldCondition_37 := by
  intro L K _ _ _ _ L₁ K₁ _ _ _ _ _ _ L₃ K₃ _ _ _ _ _ _ _ _ _ w w₁ w₃ halg hK₁ hinj hadj hw₁ hw₃
  classical
  have hunder := asIdealIdentity_7 w w₁ hw₁
  obtain ⟨F, _, _, ι, ι₂, w₄, e₀, hι, hMulEqOneLeMulOfOneLeOfOneLe_2, he₀, hordImpl⟩ :=
    IsFieldOfForallProductMapRightTheory.algebraMapEqPlaceOrder (K := L) (L := L₁) w w₁ hunder (L'' := L₃) w₃ hw₃
  have algebraMapSubscheme : ∀ x : K, IsIntegral L x → x ∈ Set.range (algebraMap L K) := fun x hx => halg x hx.isAlgebraic
  letI : Algebra L₁ F := ι₂.toAlgebra
  obtain ⟨mvPolynomialInProof_61, _, _, _, _, _, _, κ, -, hMvPolynomial_60, realInProof_102, lAlgebraMap⟩ :=
    IsFieldOfForallProductMapRightTheory.letIInProof_3 (K := L) (L := L₁) (algebraMap K K₁) hK₁ algebraMapSubscheme hadj ι ι₂ hι
  letI : Algebra L F := (ι₂.comp (algebraMap L L₁)).toAlgebra
  haveI : IsScalarTower L L₁ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  haveI : FiniteDimensional L₁ F := Module.Finite.of_restrictScalars_finite ℚ L₁ F
  set φ : K →+* mvPolynomialInProof_61 := (algebraMap K₁ mvPolynomialInProof_61).comp (algebraMap K K₁) with hφ
  have hL₁ : ∀ l : L₁, algebraMap K₁ mvPolynomialInProof_61 (algebraMap L₁ K₁ l) = algebraMap F mvPolynomialInProof_61 (ι₂ l) := fun l => by
    rw [← IsScalarTower.algebraMap_apply L₁ K₁ mvPolynomialInProof_61, IsScalarTower.algebraMap_apply L₁ F mvPolynomialInProof_61]
    rfl
  have hgen : Subfield.closure (Set.range (algebraMap F mvPolynomialInProof_61) ∪ Set.range φ) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K₁) ∪ Set.range (algebraMap K K₁)) ≤
        (Subfield.closure (Set.range (algebraMap F mvPolynomialInProof_61) ∪ Set.range φ)).comap (algebraMap K₁ mvPolynomialInProof_61) := by
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨ι₂ l, (hL₁ l).symm⟩)
      · exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
    rw [hK₁.2.2] at hle
    have hsub : Set.range (algebraMap K₁ mvPolynomialInProof_61) ⊆ Subfield.closure (Set.range (algebraMap F mvPolynomialInProof_61) ∪ Set.range φ) := by
      rintro _ ⟨y, rfl⟩
      exact hle (Subfield.mem_top y)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin F (Set.range (algebraMap K₁ mvPolynomialInProof_61)) := by
      rw [hMvPolynomial_60]
      trivial
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hz
    exact (Subfield.closure_le.2 (Set.union_subset (fun x hx => Subfield.subset_closure (Or.inl hx)) hsub)) hz
  have hpq : (algebraMap F mvPolynomialInProof_61).comp (algebraMap L F) = φ.comp (algebraMap L K) := by
    ext x
    have h1 := RingHom.congr_fun hK₁.1 x
    simp only [RingHom.comp_apply] at h1
    simp only [RingHom.comp_apply, φ, h1, hL₁]
    rfl
  have hc1 : IsCompositum ((algebraMap L₁ F).comp (algebraMap L L₁)) (algebraMap L K) (algebraMap F mvPolynomialInProof_61) φ :=
    NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_10.isCompositumAlgebraMap (algebraMap F mvPolynomialInProof_61) φ halg hpq hgen
  obtain ⟨f, hUnionIdentity_2, hfc⟩ := NumberFieldTopFormModelCondition.huHcardIdentity_3 (K := L) (L := L₁) (algebraMap L₁ F) (algebraMap F mvPolynomialInProof_61) φ
    hK₁ hc1 inferInstance
  have hfeq : f = algebraMap K₁ mvPolynomialInProof_61 := by
    apply RingHom.eq_of_eqOn_subfield_top
    rw [← hK₁.2.2]
    apply RingHom.eqOn_field_closure
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · have h1 := RingHom.congr_fun hfc.1 l
      simp only [RingHom.comp_apply] at h1
      rw [h1, hL₁]
      rfl
    · have h1 := RingHom.congr_fun hUnionIdentity_2 k
      simp only [RingHom.comp_apply] at h1
      exact h1
  rw [hfeq] at hfc
  letI : Algebra L₃ F := ι.toAlgebra
  letI : Algebra K mvPolynomialInProof_61 := φ.toAlgebra
  letI : Algebra K₃ mvPolynomialInProof_61 := κ.toAlgebra
  letI : Algebra L₃ mvPolynomialInProof_61 := ((algebraMap F mvPolynomialInProof_61).comp ι).toAlgebra
  have hIsAbovePlaceEqBy : IsAbovePlace w₃ w₄ := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hc' : ι c ≠ 0 := (_root_.map_ne_zero _).2 hc
    change w₄.valuation F (ι c) < 1 ↔ _
    rw [valuationSubringIff _ hc', valuationSubringIff _ hc, hordImpl c]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      nlinarith
    · intro h
      positivity
  exact ⟨F, mvPolynomialInProof_61, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun x => (hι x).symm, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun _ => rfl, IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun x => (lAlgebraMap x).symm, IsScalarTower.of_algebraMap_eq fun x => (realInProof_102 x).symm,
    w₄, fun c => hMulEqOneLeMulOfOneLeOfOneLe_2 c, hIsAbovePlaceEqBy, hc1, hfc⟩

end Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
