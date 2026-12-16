import P.ArithmeticHyperbolicity.ModelsAndBlowups.BaseIdentity

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem isIsoDivisibility {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J) {A A' : Subalgebra k K} (hABound_3 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (hJImpl : idealMvPolynomial_12 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hABound_3).toRingHom) ≫ ι)
    {W : X'.Opens} (hWa : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : CoordBlowupChartRingNonZeroCondition π ι am l W hW) : IsIso (ι' ∣_ W) := by
  obtain ⟨ρ₀, hOneBound_25⟩ := subschemeEqLimits hπ hABound_3 hJImpl u hu l hua hgen ha hι' hWa hW hC
  have hρ : (hWa.isoSpec.hom ≫ ρ₀) ≫ ι' = W.ι := by
    rw [Category.assoc, hOneBound_25, IsAffineOpen.isoSpec_hom_fromSpec]
  have hrange : Set.range (hWa.isoSpec.hom ≫ ρ₀) ⊆ Set.range (ι' ⁻¹ᵁ W).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ι' ((hWa.isoSpec.hom ≫ ρ₀) w) ∈ W
    rw [← Scheme.Hom.comp_apply, hρ]
    exact w.2
  have hs := IsOpenImmersion.lift_fac (ι' ⁻¹ᵁ W).ι _ hrange
  have h1 : IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange ≫ (ι' ∣_ W) = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hs, Category.id_comp,
      ← Category.assoc, hρ]
  have hA : ((ι' ∣_ W) ≫ hWa.isoSpec.hom ≫ ρ₀) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hABound_3).toRingHom) =
      (ι' ⁻¹ᵁ W).ι ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hABound_3).toRingHom) := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, ← hι', Category.assoc,
      reassoc_of% hρ, morphismRestrict_ι_assoc, Category.assoc, hι']
  have hR := congrArg (fun g => (schemeSpecIso_3 g).hom) hA
  simp only [specIdentity_14, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hR
  have hNeInProof : Subalgebra.inclusion hABound_3 (am l) ≠ 0 := fun h => ha (Subtype.ext
    (by simpa using congrArg Subtype.val h))
  have heq := adjoinRangeEq hABound_3 u hu (am l) (fun m => (hua m).symm ▸ (am m).2) hgen
    hR.symm (nonZeroDivisorsMembership_2 (ι' ⁻¹ᵁ W) hNeInProof)
  have h2 : (ι' ∣_ W) ≫ IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange = 𝟙 _ := by
    rw [← cancel_mono (ι' ⁻¹ᵁ W).ι, Category.assoc, hs, Category.id_comp]
    exact unfoldExtToSpecEq (CommRingCat.hom_ext heq.symm)
  exact ⟨⟨_, h2, h1⟩⟩

theorem wMembership_38 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J) {A A' : Subalgebra k K} (hABound_3 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (hJImpl : idealMvPolynomial_12 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (ha : am l ≠ 0) {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hABound_3).toRingHom) ≫ ι)
    (q : Spec (CommRingCat.of A')) :
    ∃ (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      CoordBlowupChartRingNonZeroCondition π ι am l W hW ∧ ι' q ∈ W := by
  have hx : ι' q ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤) := by
    change π (ι' q) ∈ ι ''ᵁ ⊤
    rw [← Scheme.Hom.comp_apply, hι', Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  obtain ⟨W₀, f, hBasicOpen, monicInProof_36, hf, hidImpl⟩ := nonZeroDivisorsEqIdeal hπ.1 hx
  have hspanImpl : Ideal.span {f} =
      Ideal.span (Set.range fun m => (coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am m)) := by
    rw [← hidImpl, comapEqCoordBlowupChartRing J π ι W₀ monicInProof_36, hJImpl, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨v, hvImpl⟩ : ∃ v, (coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am l) = v * f := by
    have hmem : (coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am l) ∈ Ideal.span {f} :=
      hspanImpl ▸ Ideal.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Γ(X', W₀.1),
      ∑ m, r m * (coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am m) = f := by
    have hmem : f ∈ Ideal.span (Set.range fun m => (coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am m)) :=
      hspanImpl ▸ Ideal.mem_span_singleton_self f
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    exact ⟨c, hc⟩
  have hq : q ∈ ι' ⁻¹ᵁ W₀.1 := hBasicOpen
  have happ := coordBlowupChartRingEqCommRingCat π ι (Subalgebra.inclusion hABound_3).toRingHom ι' hι' W₀.1 monicInProof_36
  have hβ : ∀ a : A, ι'.app W₀.1 ((coordBlowupChartRing π ι W₀.1 monicInProof_36).hom a) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv (Subalgebra.inclusion hABound_3 a)) := fun a => by
    have h := congrArg (fun g => g.hom a) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  have : Nonempty (ι' ⁻¹ᵁ W₀.1) := ⟨⟨q, hq⟩⟩
  have hinj : Function.Injective fun y : A' =>
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv y) := by
    have h1 := map_injective_of_isIntegral (X := Spec (CommRingCat.of A'))
      (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤))
    have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom :=
      ((Scheme.ΓSpecIso (CommRingCat.of A')).commRingCatIsoToRingEquiv.symm).injective
    exact h1.comp h2
  have hsplit : ∀ m, ι'.app W₀.1 ((coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am m)) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩) *
      ι'.app W₀.1 ((coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am l)) := by
    intro m
    rw [hβ, hβ, ← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [hua])
  have hNeInProof : ι'.app W₀.1 ((coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am l)) ≠ 0 := by
    rw [hβ]
    intro h0
    refine ha (Subtype.ext ?_)
    have h3 : Subalgebra.inclusion hABound_3 (am l) = 0 := by
      apply hinj
      dsimp only
      rw [h0, map_zero, map_zero]
    simpa using congrArg Subtype.val h3
  have key : ι'.app W₀.1 ((coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am l)) =
      (ι'.app W₀.1 v * ∑ m, ι'.app W₀.1 (r m) *
        (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩)) *
      ι'.app W₀.1 ((coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am l)) := by
    conv_lhs => rw [hvImpl, map_mul, ← hr, map_sum]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hsplit, mul_assoc]
  have hunit : IsUnit (ι'.app W₀.1 v) :=
    IsUnit.of_mul_eq_one _ (mul_right_cancel₀ hNeInProof (key.symm.trans (one_mul _).symm))
  refine ⟨X'.basicOpen v, W₀.2.basicOpen v, (X'.basicOpen_le v).trans monicInProof_36,
    basicOpenBasicOpenLe hJImpl W₀ monicInProof_36 f hf hidImpl l v hvImpl, ?_⟩
  have hmem : q ∈ ι' ⁻¹ᵁ X'.basicOpen v := by
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hunit]
    exact hq
  exact hmem

theorem isOpenImmersion_5 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    {A A' : Subalgebra k K} (hABound_3 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (hJImpl : idealMvPolynomial_12 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hABound_3).toRingHom) ≫ ι) :
    IsOpenImmersion ι' := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion)
    (fun W : {W : X'.Opens // IsAffineOpen W ∧
      ∃ hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤), CoordBlowupChartRingNonZeroCondition π ι am l W hW} => W.1) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨W, hWa, hW, hC, hq⟩ :=
      wMembership_38 hπ hABound_3 hJImpl u hu l hua ha hι' q
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hWa, hW, hC⟩, hq⟩
  · rintro ⟨W, hWa, hW, hC⟩
    have := isIsoDivisibility hπ hABound_3 hJImpl u hu l hua hgen ha hι' hWa hW hC
    infer_instance

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
