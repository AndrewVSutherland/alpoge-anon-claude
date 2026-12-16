import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.StrictPullbackComposition
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedPullbackSquare
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialPartComapOfSameNontrivialBoundary
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderPullbackInvariance
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.SmoothBaseChangeCompatibility
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalizationBaseChange
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.MonomialPrincipalization.LocallyMonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialSplitting
import R.ResolutionOfSingularities.EtaleCoordinates.MonomialSplittingFlatPullback
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

abbrev baseChangeProj (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChangeImpl L f).scheme ⟶ T.scheme :=
  pullback.fst T.objSpec (specMapOfFieldHom T.base L f)

abbrev baseChangeStructMap (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChangeImpl L f).scheme ⟶ Spec (CommRingCat.of L) :=
  pullback.snd T.objSpec (specMapOfFieldHom T.base L f)

private theorem comapEqD {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id]
  simp

private theorem nonMonomialPartEqN {X : Scheme.{u}} {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : IsMonomialSplitting E I M N)
    (hu : ∀ M' N' : X.IdealSheafData, IsMonomialSplitting E I M' N' → M = M' ∧ N = N') :
    nonMonomialPart E I = N := by
  have hex : ∃ q : X.IdealSheafData × X.IdealSheafData, IsMonomialSplitting E I q.1 q.2 :=
    ⟨(M, N), hs⟩
  have hch : IsMonomialSplitting E I hex.choose.1 hex.choose.2 := hex.choose_spec
  have hNN := (hu _ _ hch).2
  unfold nonMonomialPart monomialSplitting
  rw [dif_pos hex]
  exact hNN.symm

private theorem markedIdealWithBoundary_mk_congr_3 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F) :
    MarkedIdealWithBoundary.mk k A p I m E = MarkedIdealWithBoundary.mk k A q J n F := by
  subst hp; subst hI; subst hm; subst hE; rfl

private theorem isPullbackBlowupSequence (F : PrincipalizationAssignment.{u}) (B : MarkedIdealWithBoundary.{u})
    {W U : MarkedIdealWithBoundary.{u}} (h : W = U) (g : W.scheme ⟶ B.scheme) (g' : U.scheme ⟶ B.scheme)
    (hg : HEq g g')
    (hh : IsPullbackBlowupSequence g (F W).toSequenceOfBlowups (F B).toSequenceOfBlowups) :
    IsPullbackBlowupSequence g' (F U).toSequenceOfBlowups (F B).toSequenceOfBlowups := by
  subst h
  have hgg := eq_of_heq hg
  subst hgg
  exact hh

theorem krullDimSucc_eq_of_iso {A B : Scheme.{u}} (e : A ≅ B) : krullDimSucc A = krullDimSucc B := by
  have hh := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  rw [krullDimSucc_eq_withBotSuccToNat_topologicalKrullDim, krullDimSucc_eq_withBotSuccToNat_topologicalKrullDim]
  congr 1
  exact hh.topologicalKrullDim_eq

theorem isAdmissible_comap_of_iso {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B)
    (s : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData)
    (h : (MarkedIdealWithBoundary.mk k B s J m E).IsAdmissibleImpl) :
    (MarkedIdealWithBoundary.mk k A (e.hom ≫ s) (J.comap e.hom) m
      (E.map (fun D : B.IdealSheafData => D.comap e.hom))).IsAdmissibleImpl := by
  have hsmImpl : AlgebraicGeometry.Smooth s := h.smooth
  have hqc : AlgebraicGeometry.QuasiCompact s := h.quasiCompactImpl
  exact
    { charZero := h.charZero
      locallyOfFiniteType := inferInstance
      nonzeroOnComponents := nonzeroOnComponents_comap_iso_hom e J h.nonzeroOnComponents
      one_le_mult := h.one_le_mult
      quasiCompactImpl := inferInstance
      smooth := inferInstance
      sncImpl := inStrictNormalCrossingPosition_comap_iso s e E h.sncImpl }

theorem orderAtPullbackInvariant_verticalMap {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    {Y : Scheme.{u}} {g : Y ⟶ T.scheme} (hg : OrderAtPullbackInvariant T g)
    (S : MarkedPullbackSquare T g) :
    OrderAtPullbackInvariant S.lowerTriple S.left := by
  intro B b pB IBImpl EB hvalid hbpImpl Q a b' hpb A y
  refine hg B (b ≫ S.bottomImpl) pB IBImpl EB ?_ ?_ Q a (b' ≫ S.top) ?_ A y
  · exact
      { charZero := hvalid.charZero
        locallyOfFiniteType := hvalid.locallyOfFiniteType
        nonzeroOnComponents := hvalid.nonzeroOnComponents
        one_le_mult := hT.one_le_mult
        quasiCompactImpl := hvalid.quasiCompactImpl
        smooth := hvalid.smooth
        sncImpl := hvalid.sncImpl }
  · rw [Category.assoc, S.bottom_structMap]
    exact hbpImpl
  · exact hpb.paste_vert S.isPullback

theorem nonMonomialPartBaseChange_of_flat (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    NonMonomialPartBaseChange T g k' q := by
  intro S E hE hV
  have : AlgebraicGeometry.Flat S.left := S.flat_verticalMap
  obtain ⟨M, N, hMN⟩ := hG.splitting_exists S.lowerTriple S.valid
  have hu1 : ∀ M' N' : S.baseScheme.IdealSheafData,
      IsMonomialSplitting S.boundary S.ideal M' N' → M = M' ∧ N = N' :=
    fun M' N' h' => hG.splitting_unique S.lowerTriple S.valid M N M' N' hMN h'
  have h1 := isMonomialSplitting_comap_of_flat S.left hMN
  have hMNcomap : IsMonomialSplitting E (S.ideal.comap S.left) (M.comap S.left)
      (N.comap S.left) := (isMonomialSplitting_congr hE _ _ _).1 h1
  have hu2 : ∀ M' N' : S.topScheme.IdealSheafData,
      IsMonomialSplitting E (S.ideal.comap S.left) M' N' →
        M.comap S.left = M' ∧ N.comap S.left = N' :=
    fun M' N' h' => hG.splitting_unique (S.upperTriple k' q E) hV (M.comap S.left)
      (N.comap S.left) M' N' hMNcomap h'
  rw [nonMonomialPartEqN hMNcomap hu2, nonMonomialPartEqN hMN hu1]

theorem monomialPrincipalizationBaseChange_of_flat (hG : PrincipalizationGeometryHypotheses.{u}) (τ : ComapIsoInvariance.{u})
    (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat g] (hg : OrderAtPullbackInvariant T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    MonomialPrincipalizationBaseChange τ T g k' q := by
  intro S hValuationIdentity_2 E hE hSm'
  have : AlgebraicGeometry.Flat S.left := S.flat_verticalMap
  exact monomialPrincipalization_isPullbackBlowupSequence_of_flat hG.monomialInputs τ S.lowerTriple S.topScheme k'
    (S.top ≫ q) S.left E hValuationIdentity_2 hE.symm hSm'
    (fun B b pB hbpImpl IBImpl EB hvImpl Q a b' hpb A z =>
      orderAtPullbackInvariant_verticalMap hT hg S B b pB IBImpl EB hvImpl hbpImpl Q a b' hpb A z)

namespace MarkedPullbackSquare

theorem isPullback_comp_baseChangeStructMap {T : MarkedIdealWithBoundary.{u}} {L : Type u} [Field L]
    {f : T.base →+* L} (S : MarkedPullbackSquare T (baseChangeProj T L f)) :
    IsPullback S.left (S.top ≫ baseChangeStructMap T L f) S.objSpec (specMapOfFieldHom T.base L f) := by
  have h := S.isPullback.paste_vert
    (IsPullback.of_hasPullback T.objSpec (specMapOfFieldHom T.base L f))
  rw [S.bottom_structMap] at h
  exact h

end MarkedPullbackSquare

theorem commutesWithBaseChange_baseChangeProj_of_isOrderReduction (hG : PrincipalizationGeometryHypotheses.{u}) (n : ℕ)
    (F GImpl : PrincipalizationAssignment.{u}) (hF : IsOrderReduction (fun d => d ≤ n) F GImpl)
    (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    PrincipalizationBaseChange F n T (baseChangeProj T L f) L (baseChangeStructMap T L f) := by
  intro S hordImpl E hE hV hd
  have hgstable : OrderAtPullbackInvariant T (baseChangeProj T L f) :=
    orderAtPullbackInvariant_baseChange_field hG T hT L f
  have hsq : IsPullback S.left (S.top ≫ baseChangeStructMap T L f) S.objSpec
      (specMapOfFieldHom T.base L f) := MarkedPullbackSquare.isPullback_comp_baseChangeStructMap S
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : S.topScheme ≅ pullback S.objSpec (specMapOfFieldHom T.base L f),
        e.hom ≫ pullback.fst S.objSpec (specMapOfFieldHom T.base L f) = S.left ∧
          e.hom ≫ pullback.snd S.objSpec (specMapOfFieldHom T.base L f) =
            S.top ≫ baseChangeStructMap T L f :=
    ⟨hsq.isoPullback, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd⟩
  have hinvfst : e.inv ≫ S.left = pullback.fst S.objSpec (specMapOfFieldHom T.base L f) := by
    rw [← hfst, Iso.inv_hom_id_assoc]
  have hinvsnd : e.inv ≫ (S.top ≫ baseChangeStructMap T L f) =
      pullback.snd S.objSpec (specMapOfFieldHom T.base L f) := by
    rw [← hsnd, Iso.inv_hom_id_assoc]
  have h2gen : ∀ A : S.baseScheme.IdealSheafData,
      (A.comap S.left).comap e.inv =
        A.comap (pullback.fst S.objSpec (specMapOfFieldHom T.base L f)) := by
    intro A
    have h : (A.comap S.left).comap e.inv = A.comap (e.inv ≫ S.left) := by simp
    rw [h, hinvfst]
  have hideal_2 : (S.ideal.comap (pullback.fst S.objSpec (specMapOfFieldHom T.base L f))).comap e.hom
      = S.ideal.comap S.left := by
    have h : (S.ideal.comap (pullback.fst S.objSpec (specMapOfFieldHom T.base L f))).comap e.hom
        = S.ideal.comap (e.hom ≫ pullback.fst S.objSpec (specMapOfFieldHom T.base L f)) := by simp
    rw [h, hfst]
  have hmapinv : ∀ l : List S.baseScheme.IdealSheafData,
      List.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv)
          (List.map (fun D : S.baseScheme.IdealSheafData => D.comap S.left) l)
        = List.map (fun D : S.baseScheme.IdealSheafData =>
            D.comap (pullback.fst S.objSpec (specMapOfFieldHom T.base L f))) l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, h2gen a]
  have hmapback : ∀ l : List S.topScheme.IdealSheafData,
      List.map (fun D : (pullback S.objSpec (specMapOfFieldHom T.base L f)).IdealSheafData =>
          D.comap e.hom) (List.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv) l)
        = l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, comapEqD e a]
  have hdimS : S.lowerTriple.dim ≤ n := le_trans S.dim_le hdim
  have hOBS : S.lowerTriple.IsOrderBoundedByMult := (MarkedIdealWithBoundary.isOrderBoundedByMult_iff _).mpr hordImpl
  have hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary (S.lowerTriple.baseChangeImpl L f).boundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv)) := by
    have h := MarkedIdealWithBoundary.SameNontrivialBoundary.map (fun D => D.comap e.inv) (by simp) hE
    rw [hmapinv] at h
    exact h
  have h0 := isAdmissible_comap_of_iso (k := L) e.symm (S.top ≫ baseChangeStructMap T L f)
    (S.ideal.comap S.left) S.mult E hV
  simp only [Iso.symm_hom] at h0
  rw [hinvsnd, h2gen S.ideal] at h0
  have hval' : ((S.lowerTriple.baseChangeImpl L f).withBoundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).IsAdmissibleImpl := h0
  have hdim' : ((S.lowerTriple.baseChangeImpl L f).withBoundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).dim ≤ n := by
    have hde : krullDimSucc S.topScheme = krullDimSucc (pullback S.objSpec (specMapOfFieldHom T.base L f)) :=
      krullDimSucc_eq_of_iso e
    show krullDimSucc (pullback S.objSpec (specMapOfFieldHom T.base L f)) ≤ n
    rw [← hde]
    exact hd
  have hPullbackObjSpec : ∀ y : ↥(pullback S.objSpec (specMapOfFieldHom T.base L f)),
      orderAt (S.ideal.comap (pullback.fst S.objSpec (specMapOfFieldHom T.base L f))) y
        ≤ (S.mult : ℕ∞) := by
    intro y
    have hy := S.orderAt_comap_verticalMap_le_of_forall_orderAt_le hT hgstable hordImpl (e.inv y)
    have h3 : orderAt ((S.ideal.comap S.left).comap e.symm.hom) y
        = orderAt (S.ideal.comap S.left) (e.symm.hom y) :=
      orderAt_comap_of_isOpenImmersion e.symm.hom _ y
    simp only [Iso.symm_hom] at h3
    rw [h2gen S.ideal] at h3
    rw [h3]
    exact hy
  have hOB' : ((S.lowerTriple.baseChangeImpl L f).withBoundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).IsOrderBoundedByMult :=
    (MarkedIdealWithBoundary.isOrderBoundedByMult_iff _).mpr hPullbackObjSpec
  have hpullImpl := hF.base_change S.lowerTriple S.valid hdimS hOBS L f
    (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv)) hBEImpl hval' hdim' hOB'
  have htriImpl : ((((S.lowerTriple.baseChangeImpl L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ baseChangeStructMap T L f) e.hom).withBoundary E)
      = S.upperTriple L (baseChangeStructMap T L f) E :=
    markedIdealWithBoundary_mk_congr_3 rfl hideal_2 rfl rfl
  have hBE2 : MarkedIdealWithBoundary.SameNontrivialBoundary
      ((((S.lowerTriple.baseChangeImpl L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ baseChangeStructMap T L f) e.hom)).boundary E := by
    show MarkedIdealWithBoundary.SameNontrivialBoundary
      (List.map (fun D : (pullback S.objSpec (specMapOfFieldHom T.base L f)).IdealSheafData =>
        D.comap e.hom) (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))) E
    rw [hmapback]
    exact MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl E
  have hval2 : (((((S.lowerTriple.baseChangeImpl L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ baseChangeStructMap T L f) e.hom)).withBoundary E).IsAdmissibleImpl := by
    rw [htriImpl]
    exact hV
  have hdim2 : (((((S.lowerTriple.baseChangeImpl L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ baseChangeStructMap T L f) e.hom)).withBoundary E).dim ≤ n := hd
  have hOB2 : (((((S.lowerTriple.baseChangeImpl L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ baseChangeStructMap T L f) e.hom)).withBoundary E).IsOrderBoundedByMult := by
    rw [htriImpl]
    exact (MarkedIdealWithBoundary.isOrderBoundedByMult_iff _).mpr
      (fun y => S.orderAt_comap_verticalMap_le_of_forall_orderAt_le hT hgstable hordImpl y)
  have hsmE : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hsjE : AlgebraicGeometry.Surjective e.hom := inferInstance
  have hstrict := @IsOrderReduction.smooth_pullback_strict (fun d => d ≤ n) F GImpl hF
    ((S.lowerTriple.baseChangeImpl L f).withBoundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv)))
    hval' hdim' hOB' S.topScheme (S.top ≫ baseChangeStructMap T L f) e.hom hsmE hsjE hsnd E hBE2
    hval2 hdim2 hOB2
  have hres := hpullImpl.comp_isStrictPullbackSequenceOfBlowups hstrict
  rw [hfst] at hres
  exact isPullbackBlowupSequence F S.lowerTriple htriImpl S.left S.left HEq.rfl hres

theorem baseChangeCompatible_baseChangeProj_of_isOrderReduction (hG : PrincipalizationGeometryHypotheses.{u}) (τ : ComapIsoInvariance.{u}) (n : ℕ)
    (F GImpl : PrincipalizationAssignment.{u}) (hF : IsOrderReduction (fun d => d ≤ n) F GImpl)
    (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    BaseChangeCompatible τ F n T (baseChangeProj T L f) L (baseChangeStructMap T L f) := by
  have hflatImpl : AlgebraicGeometry.Flat (baseChangeProj T L f) :=
    inferInstanceAs
      (AlgebraicGeometry.Flat (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)))
  exact ⟨commutesWithBaseChange_baseChangeProj_of_isOrderReduction hG n F GImpl hF T hT hdim L f, hflatImpl,
    monomialPrincipalizationBaseChange_of_flat hG τ T hT (baseChangeProj T L f)
      (orderAtPullbackInvariant_baseChange_field hG T hT L f) L (baseChangeStructMap T L f),
    nonMonomialPartBaseChange_of_flat hG T (baseChangeProj T L f) L (baseChangeStructMap T L f),
    orderAtPullbackInvariant_baseChange_field hG T hT L f⟩

end FunctorialResolution

end
