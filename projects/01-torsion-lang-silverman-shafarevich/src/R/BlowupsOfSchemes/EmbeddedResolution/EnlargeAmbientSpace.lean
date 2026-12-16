import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.HasEtaleCoordCodim
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.EmbeddedResolution.ChartPushforward
import R.BlowupsOfSchemes.EmbeddedResolution.InactiveTotalSpacePushforward
import R.BlowupsOfSchemes.AffineSpaceCharts.EmbeddedResolutionRule
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedBlowupSequence
import R.BlowupsOfSchemes.EmbeddedResolution.EmbeddedStrictTransform
import R.BlowupsOfSchemes.BlowupSequences.SequenceIsomorphism

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem emb_comp_comp_eq_of_comp_eq (G : EmbeddingDatum k Y p) {A' : Scheme.{u}}
    (q : A' ⟶ Spec (CommRingCat.of k)) (τ : G.ambientImpl ⟶ A')
    (hτ : τ ≫ q = G.ambientStruct) :
    (G.emb ≫ τ) ≫ q = p := by
  rw [Category.assoc, hτ, G.comp_eq]

def enlargeAmbient (G : EmbeddingDatum k Y p) (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambientImpl ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData)) :
    EmbeddingDatum k Y p :=
  embeddingDatumOfClosedImmersion A' q (G.emb ≫ τ) hkerImpl (emb_comp_comp_eq_of_comp_eq G q τ hτ) hsnc

@[simp]
theorem enlargeAmbient_ambient (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambientImpl ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData)) :
    (G.enlargeAmbient A' q τ hτ hkerImpl hsnc).ambientImpl = A' := rfl

@[simp]
theorem enlargeAmbient_ambientToSpec (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambientImpl ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData)) :
    (G.enlargeAmbient A' q τ hτ hkerImpl hsnc).ambientStruct = q := rfl

@[simp]
theorem enlargeAmbient_emb (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambientImpl ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData)) :
    (G.enlargeAmbient A' q τ hτ hkerImpl hsnc).emb = G.emb ≫ τ := rfl

private theorem imageIdealSheaf_ker_eq_ker_comp {Yc A A' : Scheme.{u}} (e : Yc ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion e] (σ : A ⟶ A') :
    imageIdealSheaf σ (Scheme.Hom.ker e) = Scheme.Hom.ker (e ≫ σ) :=
  (Scheme.Hom.ker_comp e σ).symm

theorem isPushforwardBlowupSeq_ambientBlowups_enlargeAmbient [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (AlgImpl : PrincipalizationAlgorithm.{u}) (hAlg : IsFunctorialPrincipalization AlgImpl)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambientImpl ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : HasEtaleCoordCodim q τ c) :
    IsPushforwardBlowupSeq τ (G.toEmbeddedBlowupSequence AlgImpl).ambientSeq
      ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl).ambientSeq := by
  have himgImpl : imageIdealSheaf τ (Scheme.Hom.ker G.emb) = Scheme.Hom.ker (G.emb ≫ τ) :=
    imageIdealSheaf_ker_eq_ker_comp G.emb τ
  have hJImpl : NonzeroOnComponents (imageIdealSheaf τ (Scheme.Hom.ker G.emb)) := by
    rw [himgImpl]; exact hkerImpl
  have key : ∀ (J : A'.IdealSheafData) (hJ' : NonzeroOnComponents J),
      J = Scheme.Hom.ker (G.emb ≫ τ) →
      IsPushforwardBlowupSeq τ (G.toEmbeddedBlowupSequence AlgImpl).ambientSeq
        (AlgImpl k A' q J hJ' ([] : List A'.IdealSheafData) hsnc).toSequenceOfBlowups →
      IsPushforwardBlowupSeq τ (G.toEmbeddedBlowupSequence AlgImpl).ambientSeq
        ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl).ambientSeq := by
    rintro J hJ' rfl h
    exact h
  exact key _ hJImpl himgImpl
    (hAlg.pushforward k G.ambientImpl A' G.ambientStruct q τ hτ c hc hcodim
      (Scheme.Hom.ker G.emb) G.nonzeroOnComponents_ker hJImpl G.sncEmpty hsnc)

theorem isomorphic_embeddedResolutionRule_enlargeAmbient [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (G : EmbeddingDatum k Y p) (AlgImpl : PrincipalizationAlgorithm.{u}) (hAlg : IsFunctorialPrincipalization AlgImpl)
    (hw : TransitionsAreBlowupsForEmbeddings AlgImpl)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambientImpl ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : HasEtaleCoordCodim q τ c) :
    (embeddedResolutionRuleOfPrincipalization AlgImpl hw k Y p G).IsomorphicImpl_2
      (embeddedResolutionRuleOfPrincipalization AlgImpl hw k Y p (G.enlargeAmbient A' q τ hτ hkerImpl hsnc)) := by
  have P : ChartPushforward_2 (G.toEmbeddedBlowupSequence AlgImpl)
      ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl) :=
    @ChartPushforward_2.ofIsPushforwardSeq k _ _ Y _ p _ (G.toEmbeddedBlowupSequence AlgImpl)
      ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl) τ
      (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)) rfl
      (isPushforwardBlowupSeq_ambientBlowups_enlargeAmbient G AlgImpl hAlg A' q τ hτ hkerImpl hsnc c hc hcodim)
  exact P.inducedBlowupsWithoutIso_isomorphic (hw k Y p G) (hw k Y p (G.enlargeAmbient A' q τ hτ hkerImpl hsnc))

private theorem emb_comp_ambientMap_eq_enlargeAmbient_emb [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (AlgImpl : PrincipalizationAlgorithm.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambientImpl ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData)) :
    (G.toEmbeddedBlowupSequence AlgImpl).emb ≫
        (show (G.toEmbeddedBlowupSequence AlgImpl).ambientImpl ⟶
            ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl).ambientImpl from τ) =
      ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl).emb := rfl

private theorem algebraicGeometryIsClosedImmersion [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (AlgImpl : PrincipalizationAlgorithm.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambientImpl ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData)) :
    AlgebraicGeometry.IsClosedImmersion
      (show (G.toEmbeddedBlowupSequence AlgImpl).ambientImpl ⟶
          ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl).ambientImpl from τ) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)

def chartPushforwardToEmbeddedBlowup [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (AlgImpl : PrincipalizationAlgorithm.{u}) (hAlg : IsFunctorialPrincipalization AlgImpl)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambientImpl ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : HasEtaleCoordCodim q τ c) :
    ChartPushforward_2 (G.toEmbeddedBlowupSequence AlgImpl)
      ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl) :=
  @ChartPushforward_2.ofIsPushforwardSeq k _ _ Y _ p _ (G.toEmbeddedBlowupSequence AlgImpl)
    ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl) τ
    (algebraicGeometryIsClosedImmersion G AlgImpl A' q τ hτ hkerImpl hsnc)
    (emb_comp_ambientMap_eq_enlargeAmbient_emb G AlgImpl A' q τ hτ hkerImpl hsnc)
    (isPushforwardBlowupSeq_ambientBlowups_enlargeAmbient G AlgImpl hAlg A' q τ hτ hkerImpl hsnc c hc hcodim)

theorem algEqToEmbeddedBlowupSequence [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (AlgImpl : PrincipalizationAlgorithm.{u}) (hAlg : IsFunctorialPrincipalization AlgImpl)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambientImpl ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hkerImpl : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : InStrictNormalCrossingPosition q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : HasEtaleCoordCodim q τ c) :
    (G.chartPushforwardToEmbeddedBlowup AlgImpl hAlg A' q τ hτ hkerImpl hsnc c hc hcodim).ambientMap =
      (show (G.toEmbeddedBlowupSequence AlgImpl).ambientImpl ⟶
          ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl).ambientImpl from τ) :=
  @ChartPushforward_2.ofIsPushforwardSeq_ambientMap k _ _ Y _ p _ (G.toEmbeddedBlowupSequence AlgImpl)
    ((G.enlargeAmbient A' q τ hτ hkerImpl hsnc).toEmbeddedBlowupSequence AlgImpl) τ
    (algebraicGeometryIsClosedImmersion G AlgImpl A' q τ hτ hkerImpl hsnc)
    (emb_comp_ambientMap_eq_enlargeAmbient_emb G AlgImpl A' q τ hτ hkerImpl hsnc)
    (isPushforwardBlowupSeq_ambientBlowups_enlargeAmbient G AlgImpl hAlg A' q τ hτ hkerImpl hsnc c hc hcodim)

end EmbeddingDatum

end FunctorialResolution

end
