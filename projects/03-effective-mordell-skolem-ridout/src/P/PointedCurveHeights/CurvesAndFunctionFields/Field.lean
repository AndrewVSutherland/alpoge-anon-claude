import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace PerfectFieldIsFunctionFieldCondition_2

open CategoryTheory AlgebraicGeometry

attribute [local instance] ArithmeticOrderCarrier.isOpenImmersion ArithmeticOrderCarrier.isOpenImmersion_2

theorem baseIdentity {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : ArithmeticOrderCarrier R φ) :
    G.a.opensRange ⊔ G.b.opensRange = ⊤ := by
  ext x
  have hx : x ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ x
  simpa using hx

theorem algebraMapLocalization {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : ArithmeticOrderCarrier R φ)
    (ha : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (existsCharZeroIsAlgClosed_2 R φ)))
    (hb : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (existsCharZeroIsAlgClosed_2 R φ⁻¹))) :
    SmoothOfRelativeDimension 1 G.t := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun i : Bool => cond i G.a.opensRange G.b.opensRange) ?_ ?_
  · rw [iSup_bool_eq]
    exact baseIdentity G
  · intro i
    cases i
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.b (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.hSpecIdentity]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr hb
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.a (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.wittVectorSingleLe]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr ha

theorem field {F K : Type} [Field F] [Field K] [Algebra F K] {φ : K} (G : ArithmeticOrderCarrier F φ)
    [IsIntegral G.X] (hA : SubalgebraFiniteTypeFiniteTypeQuot (existsCharZeroIsAlgClosed_2 F φ)) :
    ∃ e : G.X.functionField ≃+* K, ∀ c, e (constants G.t c) = algebraMap F K c := by
  have := hA.fraction
  let gp := genericPoint (Spec (.of (existsCharZeroIsAlgClosed_2 F φ)))
  have hgp : G.a gp = genericPoint G.X := genericPoint_eq_of_isOpenImmersion G.a
  have hspImpl : G.a gp ⤳ genericPoint G.X := hgp ▸ specializes_rfl
  have : IsIso (G.X.presheaf.stalkSpecializes hspImpl) :=
    (G.X.presheaf.stalkCongr (.of_eq hgp.symm)).isIso_hom
  let ψ : G.X.functionField ⟶ (Spec (.of (existsCharZeroIsAlgClosed_2 F φ))).functionField :=
    G.X.presheaf.stalkSpecializes hspImpl ≫ G.a.stalkMap gp
  let e1 : G.X.functionField ≃+* (Spec (.of (existsCharZeroIsAlgClosed_2 F φ))).functionField :=
    (asIso ψ).commRingCatIsoToRingEquiv
  have : IsDomain (CommRingCat.of (existsCharZeroIsAlgClosed_2 F φ)) := inferInstanceAs (IsDomain (existsCharZeroIsAlgClosed_2 F φ))
  let _ : Algebra (CommRingCat.of (existsCharZeroIsAlgClosed_2 F φ)) (Spec (.of (existsCharZeroIsAlgClosed_2 F φ))).functionField :=
    instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (existsCharZeroIsAlgClosed_2 F φ))
  have := functionField_isFractionRing_of_affine (CommRingCat.of (existsCharZeroIsAlgClosed_2 F φ))
  let _ : Algebra (CommRingCat.of (existsCharZeroIsAlgClosed_2 F φ)) K := inferInstanceAs (Algebra (existsCharZeroIsAlgClosed_2 F φ) K)
  have : IsFractionRing (CommRingCat.of (existsCharZeroIsAlgClosed_2 F φ)) K := hA.fraction
  let e2 := IsLocalization.algEquiv (nonZeroDivisors (CommRingCat.of (existsCharZeroIsAlgClosed_2 F φ)))
    (Spec (.of (existsCharZeroIsAlgClosed_2 F φ))).functionField K
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ G.t.appTop ≫
      G.X.presheaf.germ ⊤ (genericPoint G.X) (by simp) ≫ ψ =
      CommRingCat.ofHom (algebraMap F (existsCharZeroIsAlgClosed_2 F φ)) ≫
        StructureSheaf.toStalk (existsCharZeroIsAlgClosed_2 F φ) gp := by
    simp only [ψ]
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
    change _ ≫ (G.a ≫ G.t).appTop ≫ _ = _
    rw [G.wittVectorSingleLe]
    change (Scheme.ΓSpecIso (.of F)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap F (existsCharZeroIsAlgClosed_2 F φ)))).appTop ≫
      (Spec (.of (existsCharZeroIsAlgClosed_2 F φ))).presheaf.germ ⊤ gp (by simp) = _
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  refine ⟨e1.trans e2.toRingEquiv, fun c => ?_⟩
  have h1 : e1 (constants G.t c) = algebraMap (CommRingCat.of (existsCharZeroIsAlgClosed_2 F φ))
      (Spec (.of (existsCharZeroIsAlgClosed_2 F φ))).functionField (algebraMap F (existsCharZeroIsAlgClosed_2 F φ) c) :=
    congrArg (fun f => f.hom c) key
  rw [RingEquiv.trans_apply, h1]
  exact e2.commutes _

end PerfectFieldIsFunctionFieldCondition_2

theorem neZeroTranscendental : BirationalCMFieldPropertiesCondition_2 := by
  intro hE iSupConstZero aevalSubalgebraCoe_3 hSR errInProof_16 hIMembership F K _ _ _ _ φ G hK hφ
  have hV : TranscendentalFiniteDimensional F K := hK.1
  have hConstantCoeffEqZero : φ ≠ 0 := hφ.ne_zero
  have hInjectiveEqMvPolynomial : Transcendental F φ⁻¹ := fun h => hφ (by simpa using h.inv)
  have hcov := (aevalSubalgebraCoe_3 F K hV φ hφ).1
  have hfin : ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin F {ψ})
      (integralClosure (Algebra.adjoin F {ψ}) K) := by
    rintro ψ (rfl | rfl)
    · exact (hE.closure F K _ hφ ((iSupConstZero F K hV).1 _ hφ)).1
    · exact (hE.closure F K _ hInjectiveEqMvPolynomial ((iSupConstZero F K hV).1 _ hInjectiveEqMvPolynomial)).1
  have : AlgebraicGeometry.IsProper G.t := (errInProof_16 F K φ G hConstantCoeffEqZero).1 hfin
  have : AlgebraicGeometry.SmoothOfRelativeDimension 1 G.t :=
    PerfectFieldIsFunctionFieldCondition_2.algebraMapLocalization G (hSR F K hV _ hcov.1).2 (hSR F K hV _ hcov.2.1).2
  have : AlgebraicGeometry.GeometricallyIntegral G.t := hIMembership F K φ G hK hφ
  let C : SmoothCurve F := ⟨G.X, G.t⟩
  have : AlgebraicGeometry.IsIntegral G.X := SmoothCurve.instIsIntegralX C
  obtain ⟨e, he⟩ := PerfectFieldIsFunctionFieldCondition_2.field (G := G) hcov.1
  have := G.isOpenImmersion; have := G.isOpenImmersion_2
  exact ⟨C, CategoryTheory.Iso.refl _, by simp [C],
    (letI : Algebra F C.field := (constants C.hom).toAlgebra; ⟨{ e with commutes' := he }⟩),
    G.a.opensRange, G.b.opensRange, AlgebraicGeometry.isAffineOpen_opensRange _,
    AlgebraicGeometry.isAffineOpen_opensRange _, PerfectFieldIsFunctionFieldCondition_2.baseIdentity G⟩

end Arithmetic.SmoothCurve
