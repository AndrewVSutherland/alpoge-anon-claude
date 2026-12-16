import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace specIdentityRange
open CategoryTheory AlgebraicGeometry

theorem chartImpl {X Y : Scheme.{0}} [IsIntegral X] {R : Type} [CommRing R]
    (ι : R →+* X.functionField) (a : Spec (.of R) ⟶ Y) [IsOpenImmersion a] (i : X ⟶ Y)
    (h : X.fromSpecStalk (genericPoint X) ≫ i = spec ι ≫ a) (y : X) (p : PrimeSpectrum R)
    (hy : i y = a p) :
    ∃ ψ : R →+* X.presheaf.stalk y,
      (algebraMap (X.presheaf.stalk y) X.functionField).comp ψ = ι ∧
        p.asIdeal = (IsLocalRing.maximalIdeal _).comap ψ := by
  have hr : Set.range (X.fromSpecStalk y ≫ i) ⊆ Set.range a := by
    rintro _ ⟨z, rfl⟩
    have hz : X.fromSpecStalk y z ⤳ y := by
      have : X.fromSpecStalk y z ∈ Set.range (X.fromSpecStalk y) := ⟨z, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hFromSpecStalkEqContinuous : i (X.fromSpecStalk y z) ⤳ i y := hz.map i.continuous
    rw [Scheme.Hom.comp_apply]
    exact hFromSpecStalkEqContinuous.mem_open a.isOpenEmbedding.isOpen_range ⟨p, hy.symm⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift a (X.fromSpecStalk y ≫ i) hr)
  have hl : Spec.map φ ≫ a = X.fromSpecStalk y ≫ i := by
    rw [hφ, IsOpenImmersion.lift_fac]
  have hgen : genericPoint X ⤳ y := (genericPoint_spec X).specializes trivial
  refine ⟨φ.hom, ?_, ?_⟩
  · have e : Spec.map (X.presheaf.stalkSpecializes hgen) ≫ Spec.map φ = spec ι := by
      rw [← cancel_mono a, Category.assoc, hl, ← Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk, h]
    rw [← Spec.map_comp] at e
    have e' := Spec.map_injective e
    have e'' := congrArg CommRingCat.Hom.hom e'
    exact e''
  · set c : Spec (X.presheaf.stalk y) := IsLocalRing.closedPoint (X.presheaf.stalk y) with hCEqAdd
    have e := congrArg (fun f : Spec (X.presheaf.stalk y) ⟶ Y => f c) hl
    simp only [Scheme.Hom.comp_apply] at e
    have hc0 : X.fromSpecStalk y c = y := Scheme.fromSpecStalk_closedPoint
    have hc : Spec.map φ c = p := by
      apply a.isOpenEmbedding.injective
      rw [e, hc0, hy]
    rw [← hc]
    rfl

theorem asIdealMembership_4 {X Y : Scheme.{0}} [IsIntegral X] {R : Type} [CommRing R]
    (ι : R →+* X.functionField) (a : Spec (.of R) ⟶ Y) [IsOpenImmersion a] (i : X ⟶ Y)
    (h : X.fromSpecStalk (genericPoint X) ≫ i = spec ι ≫ a) (y : X) (p : PrimeSpectrum R)
    (hy : i y = a p) (W : ValuationSubring X.functionField)
    (hW : W.toSubring = localRing y) :
    ∀ r : R, ι r ∈ W ∧ (r ∈ p.asIdeal ↔ W.valuation (ι r) < 1) := by
  obtain ⟨ψ, hψ, hp⟩ := chartImpl ι a i h y p hy
  have hmem : ∀ z, algebraMap (X.presheaf.stalk y) X.functionField z ∈ W := by
    intro z
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨z, rfl⟩
  let g : X.presheaf.stalk y →+* W :=
    (algebraMap (X.presheaf.stalk y) X.functionField).codRestrict W hmem
  have hg : Function.Bijective g := by
    refine ⟨fun u v huv => ?_, fun w => ?_⟩
    · have := congrArg Subtype.val huv
      exact IsFractionRing.injective (X.presheaf.stalk y) X.functionField this
    · have : (w : X.functionField) ∈ W.toSubring := w.2
      rw [hW] at this
      obtain ⟨z, hz⟩ := this
      exact ⟨z, Subtype.ext hz⟩
  let e := RingEquiv.ofBijective g hg
  intro r
  rw [← hψ]
  refine ⟨hmem _, ?_⟩
  rw [hp, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h1 : W.valuation (algebraMap _ X.functionField (ψ r)) = W.valuation (g (ψ r) : _) := rfl
  rw [RingHom.comp_apply, h1, ← ValuationSubring.valuation_lt_one_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h2 : g (ψ r) = e (ψ r) := rfl
  rw [h2, MulEquiv.isUnit_map]

theorem tMembership_19 {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) :
    t ∈ existsCharZeroIsAlgClosed_2 R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  exact isIntegral_algebraMap (x := (⟨t, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin R {t}))

theorem fMemAdjoin_3 {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ c : R, algebraMap R K c ∈ W) (t : K) (ht : t ∈ W) :
    ∀ f ∈ existsCharZeroIsAlgClosed_2 R t, f ∈ W := by
  intro f hf
  let A := Algebra.adjoin R {t}
  let submoduleInProof_61 : Subalgebra R K := { W.toSubring with algebraMap_mem' := hR }
  have hProjectiveVarietiesBound : A ≤ submoduleInProof_61 := Algebra.adjoin_le (Set.singleton_subset_iff.2 ht)
  have hA : ∀ x : A, (x : K) ∈ W := fun x => hProjectiveVarietiesBound x.2
  let g : A →+* W := (algebraMap A K).codRestrict W hA
  have hf' : IsIntegral A f := hf
  have hW : IsIntegral W f := by
    have := IsIntegral.map_of_comp_eq g (RingHom.id K) (by ext; rfl) hf'
    simpa using this
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
  rw [← hw]
  exact w.2


theorem subalgebraSubsetW {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ c : R, algebraMap R K c ∈ W) (A B : Subalgebra R K) (hA : ∀ f ∈ A, f ∈ W)
    (hB : ∀ f ∈ B, f ∈ W) : ∀ f ∈ A ⊔ B, f ∈ W := by
  let submoduleInProof_61 : Subalgebra R K := { W.toSubring with algebraMap_mem' := hR }
  exact fun f hf => (sup_le (show A ≤ submoduleInProof_61 from hA) (show B ≤ submoduleInProof_61 from hB)) hf

theorem specIdentity_15 {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : ArithmeticOrderCarrier R φ) :
    spec (existsCharZeroIsAlgClosed_2 R φ).val.toRingHom ≫ G.a = spec (existsCharZeroIsAlgClosed_2 R φ⁻¹).val.toRingHom ≫ G.b := by
  let S := existsCharZeroIsAlgClosed_2 R φ ⊔ existsCharZeroIsAlgClosed_2 R φ⁻¹
  have e1 : (existsCharZeroIsAlgClosed_2 R φ).val.toRingHom = S.val.toRingHom.comp
      (Subalgebra.inclusion (le_sup_left (b := existsCharZeroIsAlgClosed_2 R φ⁻¹))).toRingHom := rfl
  have e2 : (existsCharZeroIsAlgClosed_2 R φ⁻¹).val.toRingHom = S.val.toRingHom.comp
      (Subalgebra.inclusion (le_sup_right (a := existsCharZeroIsAlgClosed_2 R φ))).toRingHom := rfl
  rw [e1, e2]
  simp only [spec, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  congr 1
  exact G.meet.w

theorem algebraMapCodRestrictEq {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : ArithmeticOrderCarrier R φ)
    (W : ValuationSubring K) (hS : ∀ f ∈ existsCharZeroIsAlgClosed_2 R φ ⊔ existsCharZeroIsAlgClosed_2 R φ⁻¹, f ∈ W)
    (p : PrimeSpectrum (existsCharZeroIsAlgClosed_2 R φ)) (q : PrimeSpectrum (existsCharZeroIsAlgClosed_2 R φ⁻¹))
    (hp : ∀ f : existsCharZeroIsAlgClosed_2 R φ, f ∈ p.asIdeal ↔ W.valuation f.1 < 1)
    (hq : ∀ f : existsCharZeroIsAlgClosed_2 R φ⁻¹, f ∈ q.asIdeal ↔ W.valuation f.1 < 1) : G.a p = G.b q := by
  let S := existsCharZeroIsAlgClosed_2 R φ ⊔ existsCharZeroIsAlgClosed_2 R φ⁻¹
  let g : S →+* W := (algebraMap S K).codRestrict W (fun f => hS f.1 f.2)
  let r : PrimeSpectrum S := PrimeSpectrum.comap g (IsLocalRing.closedPoint W)
  have hr : ∀ f : S, f ∈ r.asIdeal ↔ W.valuation f.1 < 1 := fun f => by
    change g f ∈ IsLocalRing.maximalIdeal W ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  have e := congrArg (fun m => m r) G.meet.w
  simp only at e
  have e1 : spec (Subalgebra.inclusion (le_sup_left (b := existsCharZeroIsAlgClosed_2 R φ⁻¹))).toRingHom r = p :=
    PrimeSpectrum.ext (Ideal.ext fun f => Iff.trans (hr _) (hp f).symm)
  have e2 : spec (Subalgebra.inclusion (le_sup_right (a := existsCharZeroIsAlgClosed_2 R φ))).toRingHom r = q :=
    PrimeSpectrum.ext (Ideal.ext fun f => Iff.trans (hr _) (hq f).symm)
  rw [← e1, ← e2]
  exact e

end specIdentityRange

theorem specIdentityRange : GenusConditionCondition_17 := by
  intro _ F _ C O φ G i _ hg y W hW
  have := G.isOpenImmersion
  have := G.isOpenImmersion_2
  have hgb := hg.trans (specIdentityRange.specIdentity_15 G)
  have ha := fun p hy => specIdentityRange.asIdealMembership_4 _ G.a i hg y p hy W hW
  have hb := fun q hy => specIdentityRange.asIdealMembership_4 _ G.b i hgb y q hy W hW
  have hcov : i y ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ _
  refine ⟨fun p => ⟨fun hy => ?_, fun ⟨hφ, hp⟩ => ?_⟩,
    fun q => ⟨fun hy => ?_, fun ⟨hφ, hq⟩ => ?_⟩⟩
  · exact ⟨(ha p hy ⟨φ, specIdentityRange.tMembership_19 φ⟩).1, fun f => (ha p hy f).2⟩
  · rcases hcov with ⟨p', hp'⟩ | ⟨q, hq'⟩
    · have : p' = p :=
        PrimeSpectrum.ext (Ideal.ext fun f => ((ha p' hp'.symm f).2).trans (hp f).symm)
      rw [← hp', this]
    · have hR : ∀ c : O, algebraMap O C.field c ∈ W := fun c =>
        (hb q hq'.symm ⟨_, Subalgebra.algebraMap_mem _ c⟩).1
      have h1 := specIdentityRange.fMemAdjoin_3 W hR φ hφ
      have h2 : ∀ f ∈ existsCharZeroIsAlgClosed_2 O φ⁻¹, f ∈ W := fun f hf => (hb q hq'.symm ⟨f, hf⟩).1
      rw [← hq', specIdentityRange.algebraMapCodRestrictEq G W (specIdentityRange.subalgebraSubsetW W hR _ _ h1 h2) p q hp
        fun f => (hb q hq'.symm f).2]
  · exact ⟨(hb q hy ⟨φ⁻¹, specIdentityRange.tMembership_19 φ⁻¹⟩).1, fun f => (hb q hy f).2⟩
  · rcases hcov with ⟨p, hp'⟩ | ⟨q', hq'⟩
    · have hR : ∀ c : O, algebraMap O C.field c ∈ W := fun c =>
        (ha p hp'.symm ⟨_, Subalgebra.algebraMap_mem _ c⟩).1
      have h1 : ∀ f ∈ existsCharZeroIsAlgClosed_2 O φ, f ∈ W := fun f hf => (ha p hp'.symm ⟨f, hf⟩).1
      have h2 := specIdentityRange.fMemAdjoin_3 W hR φ⁻¹ hφ
      rw [← hp', specIdentityRange.algebraMapCodRestrictEq G W (specIdentityRange.subalgebraSubsetW W hR _ _ h1 h2) p q
        (fun f => (ha p hp'.symm f).2) hq]
    · have : q' = q :=
        PrimeSpectrum.ext (Ideal.ext fun f => ((hb q' hq'.symm f).2).trans (hq f).symm)
      rw [← hq', this]

end Arithmetic.SmoothCurve
