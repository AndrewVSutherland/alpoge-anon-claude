import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.BlowupsOfSchemes.BlowupSequences.MapStrictTransformEqStrictTransformMap
import R.BlowupsOfSchemes.BlowupSequences.IsomorphismTransport
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace IsPushforwardBlowupSeq

private theorem schemeIdentity_21 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Scheme.Hom.ker (f ≫ g) = Scheme.Hom.ker ((Scheme.Hom.ker f).subschemeι ≫ g) :=
  (ker_comp_eq_imageIdealSheaf_ker f g).trans (imageIdealSheaf_eq_ker g f.ker)

theorem comp {Y H X : Scheme.{u}} (σ : Y ⟶ H) [IsClosedImmersion σ]
    (ρ : H ⟶ X) [IsClosedImmersion ρ]
    {s : SequenceOfBlowups Y} {t : SequenceOfBlowups H} {u : SequenceOfBlowups X}
    (hNt : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hNu : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsNoetherian (u.schemeAt i))
    (hst : IsPushforwardBlowupSeq σ s t) (htu : IsPushforwardBlowupSeq ρ t u) :
    IsPushforwardBlowupSeq (σ ≫ ρ) s u := by
  obtain ⟨hl1Impl, a, haciImpl, ha0, hasq, hac, hak⟩ := hst
  obtain ⟨hl2Impl, b, hbci, hb0Impl, hbsq, hbc, hbkImpl⟩ := htu
  refine ⟨hl1Impl.trans hl2Impl, fun i hi => a i hi ≫ b i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hitImpl : i ≤ t.length := by omega
    have := haciImpl i hi
    have := hbci i hitImpl
    show IsClosedImmersion (a i hi ≫ b i hitImpl)
    infer_instance
  · show (a 0 (Nat.zero_le _) ≫ b 0 (Nat.zero_le _)) ≫ u.isoZero.hom
      = s.isoZero.hom ≫ (σ ≫ ρ)
    rw [Category.assoc, hb0Impl, ← Category.assoc, ha0, Category.assoc]
  · intro i hi
    have hitImpl : i < t.length := by omega
    show (a (i + 1) hi ≫ b (i + 1) hitImpl) ≫ u.transitionMapSucc i
      = s.transitionMapSucc i ≫ (a i hi.le ≫ b i hitImpl.le)
    rw [Category.assoc, hbsq i hitImpl, ← Category.assoc, hasq i hi, Category.assoc]
  · intro i hi
    have hitImpl : i < t.length := by omega
    have := haciImpl i hi.le
    have := hbci i hitImpl.le
    show u.center i = imageIdealSheaf (a i hi.le ≫ b i hitImpl.le) (s.center i)
    rw [hbc i hitImpl, hac i hi, imageIdealSheaf_comp]
  · intro i hi
    have hitImpl : i < t.length := by omega
    have hiu : i < u.length := by omega
    have := hbci i hitImpl.le
    have := hbci (i + 1) hitImpl
    have := haciImpl i hi.le
    have := haciImpl (i + 1) hi
    have := hNt (i + 1) hitImpl
    have := hNu (i + 1) hiu
    have hkerImpl : Scheme.Hom.ker (b (i + 1) hitImpl)
        = strictTransform (u.transitionMapSucc i)
            (Scheme.Hom.ker ((t.center i).subschemeι ≫ b i hitImpl.le))
            (Scheme.Hom.ker (b i hitImpl.le)) := by
      rw [hbkImpl i hitImpl, hbc i hitImpl, imageIdealSheaf_eq_ker]
    have key := image_strictTransform_eq_strictTransform_image (b i hitImpl.le) (t.center i)
      (Scheme.Hom.ker (a i hi.le)) (t.transitionMapSucc i) (u.transitionMapSucc i) (b (i + 1) hitImpl)
      (hbsq i hitImpl) hkerImpl
    have hL : Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) hitImpl)
        = Scheme.Hom.ker ((strictTransform (t.transitionMapSucc i) (t.center i)
            (Scheme.Hom.ker (a i hi.le))).subschemeι ≫ b (i + 1) hitImpl) := by
      rw [schemeIdentity_21, hak i hi]
    have hD : Scheme.Hom.ker (a i hi.le ≫ b i hitImpl.le)
        = Scheme.Hom.ker ((Scheme.Hom.ker (a i hi.le)).subschemeι ≫ b i hitImpl.le) :=
      schemeIdentity_21 _ _
    have hC : u.center i = Scheme.Hom.ker ((t.center i).subschemeι ≫ b i hitImpl.le) := by
      rw [hbc i hitImpl, imageIdealSheaf_eq_ker]
    show Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) hitImpl)
      = strictTransform (u.transitionMapSucc i) (u.center i)
          (Scheme.Hom.ker (a i hi.le ≫ b i hitImpl.le))
    rw [hL, key, hC, hD]

theorem of_isomorphic_source {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : SequenceOfBlowups S} {t : SequenceOfBlowups X}
    (hs : s.IsomorphicImpl_2 s') (h : IsPushforwardBlowupSeq j s t) :
    IsPushforwardBlowupSeq j s' t := by
  obtain ⟨hlen, e, h0, hsqe, hce⟩ := hs
  have hpb : IsStrictPullbackBlowupSeq (𝟙 S) s' s := by
    refine ⟨hlen.symm, fun i hi => (e i (by omega)).inv, ?_, ?_, ?_⟩
    · show (e 0 (Nat.zero_le _)).inv ≫ s.isoZero.hom = s'.isoZero.hom ≫ 𝟙 S
      rw [Category.comp_id, ← h0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · intro i hi
      have hi' : i < s.length := by omega
      have hsq : (e (i + 1) hi').inv ≫ s.transitionMapSucc i
          = s'.transitionMapSucc i ≫ (e i hi'.le).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, hsqe i hi', Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      show IsPullback ((e (i + 1) hi').inv) (s'.transitionMapSucc i) (s.transitionMapSucc i)
        ((e i hi'.le).inv)
      exact IsPullback.of_horiz_isIso ⟨hsq⟩
    · intro i hi
      have hi' : i < s.length := by omega
      have h1 : imageIdealSheaf (e i hi'.le).hom ((s'.center i).comap (e i hi'.le).hom)
          = imageIdealSheaf (e i hi'.le).hom (s.center i) := by rw [hce i hi']
      rw [imageIdealSheaf_comap] at h1
      have h2 : inv (e i hi'.le).hom = (e i hi'.le).inv :=
        IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id (e i hi'.le))
      show s'.center i = (s.center i).comap ((e i hi'.le).inv)
      rw [h1, imageIdealSheaf_eq_comap_inv, h2]
  exact IsPushforwardBlowupSeq.iso_hom_comp (𝟙 S) j j (Category.id_comp j).symm hpb h

theorem isPushforwardBlowupSeq_2 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : SequenceOfBlowups S} {t t' : SequenceOfBlowups X}
    (hs : s.IsomorphicImpl_2 s') (ht : t.IsomorphicImpl_2 t') (h : IsPushforwardBlowupSeq j s t) :
    IsPushforwardBlowupSeq j s' t' :=
  IsPushforwardBlowupSeq.of_isomorphic j (of_isomorphic_source j hs h) ht

end IsPushforwardBlowupSeq

end FunctorialResolution
