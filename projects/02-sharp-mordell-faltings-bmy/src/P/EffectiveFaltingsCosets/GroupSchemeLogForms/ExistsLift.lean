import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Opens

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent Limits

noncomputable section

namespace GroundMvPolynomialCondition

variable {K : Ground} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : GrpOverSpecDomainData K}
  {T : MvPolynomialGroupMapIdDualNumberData ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)}
  {o : Fin (r + 1)} (ho : T.CommGroupTopologicalSpaceOpenData o) (hψ : NumberFieldIdealCondition_2 T ψ)

include hψ in
theorem monoInProof_24 : Mono (awayMvPolynomial ψ ho) :=
  ⟨fun {Z} g₁ g₂ h => Z.affineCover.hom_ext g₁ g₂ fun _ =>
    specMapPreimageEq ho hψ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (Z.affineCover.f _ ≫ ·) h).trans (Category.assoc _ _ _).symm))⟩

theorem topLeOpens : ⊤ ≤ awayMvPolynomial ψ ho ⁻¹ᵁ opensInProof_4 hψ o :=
  (toMulIffRelativeInequalityAt hψ (coordBlowupChartRing_2 ho) o).2 ⟨_, relativeInequalityAt_21 ho⟩

theorem exists_liftImpl {A : CommRingCat} (f : Spec A ⟶ G.X.left) (hf : ⊤ ≤ f ⁻¹ᵁ opensInProof_4 hψ o) :
    ∃ g : Spec A ⟶ Spec (.of (coordBlowupChartRing ρ o)), g ≫ awayMvPolynomial ψ ho = f := by
  letI := specPreimage f
  have hP := toMulInProof (ψ := ψ) f (letIInProof_21 f)
  obtain ⟨y, hy⟩ := (toMulIffRelativeInequalityAt hψ (algHomLiftEquiv (ψ := ψ) f (letIInProof_21 f)) o).1 (by rw [hP]; exact hf)
  exact ⟨_, (toMulEqSpecMap ho hψ hy).symm.trans hP⟩

theorem topLeOpens_2 {Y : Scheme} (f : Y ⟶ (opensInProof_4 hψ o).toScheme) :
    ⊤ ≤ (f ≫ (opensInProof_4 hψ o).ι) ⁻¹ᵁ opensInProof_4 hψ o := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact le_rfl

def specCoordBlowupChartRing {A : CommRingCat} (f : Spec A ⟶ (opensInProof_4 hψ o).toScheme) : Spec A ⟶ Spec (.of (coordBlowupChartRing ρ o)) :=
  (exists_liftImpl ho hψ (f ≫ (opensInProof_4 hψ o).ι) (topLeOpens_2 hψ f)).choose

theorem opensIdentity {A : CommRingCat} (f : Spec A ⟶ (opensInProof_4 hψ o).toScheme) :
    specCoordBlowupChartRing ho hψ f ≫ awayMvPolynomial ψ ho = f ≫ (opensInProof_4 hψ o).ι :=
  (exists_liftImpl ho hψ (f ≫ (opensInProof_4 hψ o).ι) (topLeOpens_2 hψ f)).choose_spec

def opensToScheme : (opensInProof_4 hψ o).toScheme ⟶ Spec (.of (coordBlowupChartRing ρ o)) :=
  (opensInProof_4 hψ o).toScheme.affineCover.glueMorphisms 
    (fun i => specCoordBlowupChartRing ho hψ ((opensInProof_4 hψ o).toScheme.affineCover.f i)) fun i k => by
    haveI := monoInProof_24 ho hψ
    refine (cancel_mono (awayMvPolynomial ψ ho)).1 ((Category.assoc _ _ _).trans ?_)
    refine ((congrArg (pullback.fst _ _ ≫ ·) (opensIdentity ho hψ _)).trans ?_).trans (Category.assoc _ _ _).symm
    refine (pullback.condition_assoc _).trans ?_
    exact (congrArg (pullback.snd _ _ ≫ ·) (opensIdentity ho hψ _)).symm

theorem opensIdentity_2 : opensToScheme ho hψ ≫ awayMvPolynomial ψ ho = (opensInProof_4 hψ o).ι :=
  Scheme.Cover.hom_ext (opensInProof_4 hψ o).toScheme.affineCover _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ awayMvPolynomial ψ ho) (Scheme.Cover.ι_glueMorphisms _ _ _ i)).trans
      (opensIdentity ho hψ _))

theorem rangeInclusion_17 : Set.range (awayMvPolynomial ψ ho) ⊆ Set.range (opensInProof_4 hψ o).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨b, rfl⟩
  exact topLeOpens ho hψ (show b ∈ ⊤ from trivial)

include ho in
theorem isAffineOpenOpens : IsAffineOpen (opensInProof_4 hψ o) := by
  haveI := monoInProof_24 ho hψ
  let u := IsOpenImmersion.lift (opensInProof_4 hψ o).ι (awayMvPolynomial ψ ho) (rangeInclusion_17 ho hψ)
  have hu : u ≫ (opensInProof_4 hψ o).ι = awayMvPolynomial ψ ho := IsOpenImmersion.lift_fac _ _ _
  have h₁ : opensToScheme ho hψ ≫ u = 𝟙 _ := by
    rw [← cancel_mono (opensInProof_4 hψ o).ι, Category.assoc, hu, opensIdentity_2, Category.id_comp]
  have h₂ : u ≫ opensToScheme ho hψ = 𝟙 _ := by
    rw [← cancel_mono (awayMvPolynomial ψ ho), Category.assoc, opensIdentity_2, hu, Category.id_comp]
  haveI : IsIso (opensToScheme ho hψ) := ⟨⟨u, h₁, h₂⟩⟩
  exact IsAffine.of_isIso (opensToScheme ho hψ)

end GroundMvPolynomialCondition

end

end AbelianSetting.GrpOverSpecDomainData
