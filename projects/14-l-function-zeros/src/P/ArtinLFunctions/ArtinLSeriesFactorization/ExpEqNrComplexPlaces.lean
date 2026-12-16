module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition
public import P.ArtinLFunctions.GaloisRepresentations.KeyHeightOneSpectrum
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExpEqDedekindZeta2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.DualNumber
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition.NrRealPlacesDedekindZetaTheory

open NumberField NumberField.InfinitePlace Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem intermediateFieldIdentity_26 (K' : Subgroup Gal(M/ℚ)) :
    subgroupGal (IntermediateField.fixedField K') M = K' := by
  refine Eq.trans ?_ (IntermediateField.fixingSubgroup_fixedField K')
  ext σ
  change (∀ x : IntermediateField.fixedField K', σ (algebraMap _ M x) = algebraMap _ M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField K' : Set M))
  rw [mem_fixingSubgroup_iff]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h x => h x x.2⟩

theorem artinLSeriesIdentity_12 {H H' : Subgroup Gal(M/ℚ)} (h : H = H') :
    artinLSeries_3 H (1 : H →* ℂˣ) = artinLSeries_3 H' (1 : H' →* ℂˣ) := by
  subst h
  rfl

theorem algebraMapEqEmbedding_3 {E : Type} [Field E] [NumberField E] [Algebra E M] [IsGalois E M]
    (v : {v : InfinitePlace E // v.IsReal}) :
    ∃ (φ : M →+* ℂ) (τ : Gal(M/E)), φ.comp (algebraMap E M) = v.1.embedding ∧
      ComplexEmbedding.IsConj φ τ := by
  have h1 := ComplexEmbedding.lift_comp_algebraMap M v.1.embedding
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)).comp
      (algebraMap E M) = (ComplexEmbedding.lift M v.1.embedding).comp (algebraMap E M) := by
    rw [ComplexEmbedding.conjugate_comp, h1]
    exact ComplexEmbedding.isReal_iff.1 (isReal_iff.1 v.2)
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (ComplexEmbedding.lift M v.1.embedding)
    (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)) h2.symm
  exact ⟨_, σ.symm, h1, hσ.symm⟩

theorem expEqNrComplexPlaces (hR : NumberFieldIsGaloisCondition) (K' : Subgroup Gal(M/ℚ)) (φ : M →+* ℂ)
    (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M'),
      (∀ s : ℂ, 1 < s.re →
        Complex.exp (artinLSeries_6 (artinLSeries_3 K' (1 : K' →* ℂˣ)) s) = dedekindZeta M' s) ∧
      ((nrRealPlaces M' + nrComplexPlaces M' : ℕ) : ℂ) =
        (artinLSeries_3 K' (1 : K' →* ℂˣ) 1 + artinLSeries_3 K' (1 : K' →* ℂˣ) τ) / 2 ∧
      ((nrComplexPlaces M' : ℕ) : ℂ) =
        (artinLSeries_3 K' (1 : K' →* ℂˣ) 1 - artinLSeries_3 K' (1 : K' →* ℂˣ) τ) / 2 := by
  refine ⟨IntermediateField.fixedField K', inferInstance, inferInstance, ?_⟩
  have hsub := intermediateFieldIdentity_26 K'
  have hind : artinLSeries_3 K' (1 : K' →* ℂˣ) = subtypeToMonoidHom (subgroupGal (IntermediateField.fixedField K') M)
      (galInProof_3 (fun _ : Gal(M/IntermediateField.fixedField K') => (1 : ℂ))) := by
    rw [← artinLSeriesIdentity_12 hsub]
    funext g
    simp only [artinLSeries_3, MonoidHom.one_apply, Units.val_one]
    rfl
  obtain ⟨c, -, hc⟩ := hR (IntermediateField.fixedField K') M
    (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
  have hRealEqTrue : c.infinitePlaceIsReal.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hvImpl
    obtain ⟨φ', τ', hφ', hτ'⟩ := algebraMapEqEmbedding_3 (M := M) v
    exact (hc v φ' τ' hφ' hτ').1 hvImpl (MonoidHom.one_apply τ')
  have hch : artinLSeries_3 (subgroupGal (IntermediateField.fixedField K') M)
      (subgroupGal_3 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)) =
        artinLSeries_3 K' (1 : K' →* ℂˣ) := by
    rw [show subgroupGal_3 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ) = 1 from
      MonoidHom.one_comp _]
    exact artinLSeriesIdentity_12 hsub
  obtain ⟨g1, g2⟩ := GalIsDedekindDomainTheory.nrRealPlacesEqCard (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
    c hc φ τ hτ
  rw [hRealEqTrue, Nat.sub_zero, hch] at g1
  rw [hRealEqTrue, zero_add, hch] at g2
  refine ⟨fun s hs => ?_, g1, g2⟩
  rw [hind, GalIsDedekindDomainTheory.keyHeightOneSpectrum _ hs, GalIsDedekindDomainTheory.expEqDedekindZeta hs]

end ArtinLSeries.FiniteDimensionalSubalgebraCondition.NrRealPlacesDedekindZetaTheory
