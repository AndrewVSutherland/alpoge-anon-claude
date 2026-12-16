import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubmodule
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.OrderReduction.LowerDimReductionFieldBaseChange
import R.ResolutionOfSingularities.OrderReduction.LowerDimReductionSmoothPullback
import R.ResolutionOfSingularities.OrderReduction.CoverMapSurjective
import R.ResolutionOfSingularities.OrderReduction.MaxContactGeometryHypotheses
import R.ResolutionOfSingularities.OrderReduction.CoverMaxContactIdeal
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.MaxContactResolution
import R.ResolutionOfSingularities.OrderReduction.CoverTriple
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.EmptyOrderLocusAfterReduction
import R.ResolutionOfSingularities.OrderReduction.FaithfullyFlatDescent
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparationBaseChange
import R.ResolutionOfSingularities.OrderReduction.SeparateBoundaryFieldBaseChange
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace FunctorialResolution

namespace OrderReductionFieldBaseChange

def dropTrivialBoundaryBaseFieldHom (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (MaxContactReduction.dropTrivialBoundary T).base →+* L := f

def coverBaseFieldHom (A : MarkedIdealWithBoundary.{u}) (hvImpl : A.IsAdmissibleImpl) (L : Type u) [Field L]
    (f : A.base →+* L) : (MaxContactCoverData.coverTriple A hvImpl).base →+* L := f

theorem coverTriple_structureMorphism_eq (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (MaxContactCoverData.coverTriple T hvImpl).objSpec = MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec :=
  MaxContactCoverData.coverTriple_structureMorphism T hvImpl

theorem surjective_baseChange_fst (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) :
    AlgebraicGeometry.Surjective (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
    (CategoryTheory.IsPullback.of_hasPullback T.objSpec (specMapOfFieldHom T.base L f)).flip
    (FunctorialResolution.instSurjectiveSpecMapOfFieldHom T.base L f)

theorem orderAtLeastLocus_baseChange_eq_empty (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L]
    (f : T.base →+* L)
    (hordImpl : ∀ y : ↥(T.baseChangeImpl L f).scheme,
      orderAt (T.baseChangeImpl L f).ideal y
        = orderAt T.ideal ((pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) y))
    (hemp : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    orderAtLeastLocus (T.baseChangeImpl L f).ideal T.mult = (∅ : Set ↥(T.baseChangeImpl L f).scheme) := by
  apply Set.subset_empty_iff.mp
  intro y hy
  have h1 := (mem_orderAtLeastLocus_iff (T.baseChangeImpl L f).ideal T.mult y).1 hy
  rw [hordImpl y] at h1
  have h2 : (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) y ∈ orderAtLeastLocus T.ideal T.mult :=
    (mem_orderAtLeastLocus_iff T.ideal T.mult _).2 h1
  rw [hemp] at h2
  simp at h2

def ValidBaseChange : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.IsAdmissibleImpl → (T.baseChangeImpl L f).IsAdmissibleImpl

def OrderAtBaseChangeEq : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.IsAdmissibleImpl → ∀ y : ↥(T.baseChangeImpl L f).scheme,
      orderAt (T.baseChangeImpl L f).ideal y
        = orderAt T.ideal ((pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) y)

def MaxContactHypersurfaceBaseChange : Prop :=
  ∀ (S : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] [CharZero L] (f : S.base →+* L),
    S.IsAdmissibleImpl → (S.baseChangeImpl L f).IsAdmissibleImpl →
    ∀ H : S.scheme.IdealSheafData,
      (∀ [AlgebraicGeometry.LocallyOfFiniteType S.objSpec],
        IsMaxContactHypersurface S.base S.objSpec S.ideal S.mult H) →
      InStrictNormalCrossingPosition S.objSpec [H] →
      ((∀ [AlgebraicGeometry.LocallyOfFiniteType (S.baseChangeImpl L f).objSpec],
          IsMaxContactHypersurface (S.baseChangeImpl L f).base (S.baseChangeImpl L f).objSpec
            (S.baseChangeImpl L f).ideal (S.baseChangeImpl L f).mult
            (H.comap (pullback.fst S.objSpec (specMapOfFieldHom S.base L f)))) ∧
        InStrictNormalCrossingPosition (S.baseChangeImpl L f).objSpec
          [H.comap (pullback.fst S.objSpec (specMapOfFieldHom S.base L f))])

private theorem comp_assoc_eq_of_eq_comp {X Y Z W V : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ W) (b : Y ⟶ Z) (c : Z ⟶ W) (r : X ⟶ V) (s : V ⟶ W)
    (hq : q = b ≫ c) (h : p ≫ q = r ≫ s) :
    (p ≫ b) ≫ c = r ≫ s := by
  rw [Category.assoc, ← hq]
  exact h

theorem coverBaseChangeMap_condition (A : MarkedIdealWithBoundary.{u}) (hvImpl : A.IsAdmissibleImpl) (L : Type u) [Field L]
    (f : A.base →+* L) :
    (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
          (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))
        ≫ MaxContactCoverData.coverMapImpl A hvImpl) ≫ A.objSpec
      = pullback.snd (MaxContactCoverData.coverTriple A hvImpl).objSpec
          (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))
        ≫ specMapOfFieldHom A.base L f :=
  comp_assoc_eq_of_eq_comp
    (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
      (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f)))
    (MaxContactCoverData.coverTriple A hvImpl).objSpec
    (MaxContactCoverData.coverMapImpl A hvImpl)
    A.objSpec
    (pullback.snd (MaxContactCoverData.coverTriple A hvImpl).objSpec
      (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f)))
    (specMapOfFieldHom A.base L f)
    (coverTriple_structureMorphism_eq A hvImpl)
    pullback.condition

def coverBaseChangeMap (A : MarkedIdealWithBoundary.{u}) (hvImpl : A.IsAdmissibleImpl) (L : Type u) [Field L]
    (f : A.base →+* L) :
    ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).scheme ⟶
      (A.baseChangeImpl L f).scheme :=
  pullback.lift
    (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
        (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))
      ≫ MaxContactCoverData.coverMapImpl A hvImpl)
    (pullback.snd (MaxContactCoverData.coverTriple A hvImpl).objSpec
      (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f)))
    (coverBaseChangeMap_condition A hvImpl L f)

abbrev coverBaseChangeFiber (A : MarkedIdealWithBoundary.{u}) (hvImpl : A.IsAdmissibleImpl) (L : Type u) [Field L]
    (f : A.base →+* L) (hv' : (A.baseChangeImpl L f).IsAdmissibleImpl) : Scheme.{u} :=
  pullback (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)

private theorem decide_eq_true_iff_self (p : Prop) (i : Decidable p) :
    (@decide p i = true) ↔ p := by
  cases i with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hp => absurd hp h⟩

private theorem not_decide_eq_true_iff_not (p : Prop) (i : Decidable p) :
    ((!(@decide p i)) = true) ↔ ¬ p := by
  cases i with
  | isTrue h => exact ⟨fun hb => Bool.noConfusion hb, fun hn => absurd h hn⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem nontrivialPart_eq_filter {X : Scheme.{u}}
    {q : X.IdealSheafData → Bool} (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (E : List X.IdealSheafData) :
    MarkedIdealWithBoundary.nontrivialPart E = List.filter q E := by
  unfold MarkedIdealWithBoundary.nontrivialPart
  refine congrArg (fun r => List.filter r E) (funext fun D => ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [hq D]
  exact not_decide_eq_true_iff_not _ _

private theorem filter_map_comap {X Y : Scheme.{u}} (g : X ⟶ Y)
    (p : Y.IdealSheafData → Bool) (q : X.IdealSheafData → Bool)
    (hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D) (E : List Y.IdealSheafData) :
    List.filter q (List.map (fun D => D.comap g) E)
      = List.map (fun D => D.comap g) (List.filter p E) := by
  induction E with
  | nil => simp
  | cons D E ih =>
      cases hD : p D
      · simp [hpq D, hD, ih]
      · simp [hpq D, hD, ih]

private theorem filter_eq_map_filter_of_nontrivialPart_eq {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.Surjective g]
    {p : Y.IdealSheafData → Bool} {q : X.IdealSheafData → Bool}
    {E : List Y.IdealSheafData} {E' : List X.IdealSheafData}
    (hp : ∀ D : Y.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (hEE : MarkedIdealWithBoundary.nontrivialPart (List.map (fun D => D.comap g) E)
      = MarkedIdealWithBoundary.nontrivialPart E') :
    List.filter q E' = List.map (fun D => D.comap g) (List.filter p E) := by
  have hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D := by
    intro D
    refine Bool.eq_iff_iff.mpr ?_
    rw [hq, hp]
    exact comap_ne_top_iff_of_surjective g D
  have h1 : List.filter q (List.map (fun D => D.comap g) E) = List.filter q E' := by
    rw [← nontrivialPart_eq_filter hq (List.map (fun D => D.comap g) E),
      ← nontrivialPart_eq_filter hq E']
    exact hEE
  rw [← h1]
  exact filter_map_comap g p q hpq E

theorem dropTrivialBoundary_withBoundary_baseChange (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E') :
    MaxContactReduction.dropTrivialBoundary ((T.baseChangeImpl L f).withBoundary E')
      = (MaxContactReduction.dropTrivialBoundary T).baseChangeImpl L (dropTrivialBoundaryBaseFieldHom T L f) := by
  have hsurj : AlgebraicGeometry.Surjective
      (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) :=
    surjective_baseChange_fst T L f
  have hb : (MaxContactReduction.dropTrivialBoundary ((T.baseChangeImpl L f).withBoundary E')).boundary
      = List.map (fun D => D.comap (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)))
          (MaxContactReduction.dropTrivialBoundary T).boundary := by
    rw [MaxContactReduction.dropTrivialBoundary_boundary, MaxContactReduction.dropTrivialBoundary_boundary,
      MarkedIdealWithBoundary.withBoundary_boundary]
    refine filter_eq_map_filter_of_nontrivialPart_eq
      (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) ?_ ?_ ?_
    · intro _
      exact decide_eq_true_iff_self _ _
    · intro _
      exact decide_eq_true_iff_self _ _
    · have h := (MarkedIdealWithBoundary.sameNontrivialBoundary_iff ((T.baseChangeImpl L f).boundary) E').mp hE
      rw [MarkedIdealWithBoundary.baseChange_boundary] at h
      exact h
  exact congrArg (fun E : List (T.baseChangeImpl L f).scheme.IdealSheafData =>
    (T.baseChangeImpl L f).withBoundary E) hb

private theorem comap_comap_comap {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (I : X.IdealSheafData) : ((I.comap p).comap c).comap q = I.comap (q ≫ c ≫ p) := by
  simp [Scheme.IdealSheafData.comap_comp]

private theorem map_comap_comap_comap {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (E : List X.IdealSheafData) :
    List.map (fun D => D.comap q)
        (List.map (fun D => D.comap c) (List.map (fun D => D.comap p) E))
      = List.map (fun D => D.comap (q ≫ c ≫ p)) E := by
  induction E with
  | nil => rfl
  | cons D EsImpl ih => simp only [List.map_cons, comap_comap_comap, ih]

private theorem comap_eq_comap_of_comp_eq {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (I : X.IdealSheafData) (I₁ : S₁.IdealSheafData) (I₂ : S₂.IdealSheafData)
    (h₁ : I₁ = (I.comap p₁).comap c₁) (h₂ : I₂ = (I.comap p₂).comap c₂)
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    I₁.comap q₁ = I₂.comap q₂ := by
  subst h₁
  subst h₂
  rw [comap_comap_comap, comap_comap_comap, hk]

private theorem map_comap_eq_map_comap_of_comp_eq {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (E : List X.IdealSheafData) (E₁ : List S₁.IdealSheafData) (E₂ : List S₂.IdealSheafData)
    (h₁ : E₁ = List.map (fun D => D.comap c₁) (List.map (fun D => D.comap p₁) E))
    (h₂ : E₂ = List.map (fun D => D.comap c₂) (List.map (fun D => D.comap p₂) E))
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    List.map (fun D => D.comap q₁) E₁ = List.map (fun D => D.comap q₂) E₂ := by
  subst h₁
  subst h₂
  rw [map_comap_comap_comap, map_comap_comap_comap, hk]

private theorem comp_structureMorphism_eq_of_comp_eq {Q S₁ S₂ Y W : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y) (c₂ : S₂ ⟶ Y) (sY : Y ⟶ W)
    (s₁ : S₁ ⟶ W) (s₂ : S₂ ⟶ W)
    (h₁ : s₁ = c₁ ≫ sY) (h₂ : c₂ ≫ sY = s₂) (hpc : q₁ ≫ c₁ = q₂ ≫ c₂) :
    q₁ ≫ s₁ = q₂ ≫ s₂ := by
  subst h₁
  subst h₂
  rw [← Category.assoc, hpc, Category.assoc]

private theorem comp_comp_eq_comp_comp {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (cc : S₂ ⟶ Y₁)
    (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (hpc : q₁ ≫ c₁ = q₂ ≫ cc) (hcf : cc ≫ p₁ = c₂ ≫ p₂) :
    q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂ := by
  rw [← Category.assoc, hpc, Category.assoc, hcf]

private theorem markedIdealWithBoundary_mk_congr_2 (k : Type u) [Field k] (Y : Scheme.{u})
    (q q' : Y ⟶ Spec (CommRingCat.of k)) (I I' : Y.IdealSheafData) (m : ℕ)
    (E E' : List Y.IdealSheafData) (hq : q = q') (hI : I = I') (hE : E = E') :
    MarkedIdealWithBoundary.mk k Y q I m E = MarkedIdealWithBoundary.mk k Y q' I' m E' := by
  subst hq
  subst hI
  subst hE
  rfl

theorem pullbackAlong_coverBaseChangeFiber_eq (hderiv : DerivIdealSheafIterateCommBaseChange.{u})
    (A : MarkedIdealWithBoundary.{u}) (hvImpl : A.IsAdmissibleImpl) (L : Type u) [Field L] [CharZero L]
    (f : A.base →+* L) (hv' : (A.baseChangeImpl L f).IsAdmissibleImpl) :
    (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').pullbackAlong
        (coverBaseChangeFiber A hvImpl L f hv')
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)
          ≫ (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').objSpec)
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))
      = ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).pullbackAlong
        (coverBaseChangeFiber A hvImpl L f hv')
        (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)
          ≫ ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L
              (coverBaseFieldHom A hvImpl L f)).objSpec)
        (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f)) := by
  have hcf : coverBaseChangeMap A hvImpl L f ≫ pullback.fst A.objSpec (specMapOfFieldHom A.base L f)
      = pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
          (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))
        ≫ MaxContactCoverData.coverMapImpl A hvImpl := by
    unfold coverBaseChangeMap
    exact pullback.lift_fst _ _ _
  have hcs : coverBaseChangeMap A hvImpl L f ≫ (A.baseChangeImpl L f).objSpec
      = ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).objSpec := by
    simp only [MarkedIdealWithBoundary.baseChange_structureMorphism]
    unfold coverBaseChangeMap
    exact pullback.lift_snd _ _ _
  have hT : MaxContactCoverData.schemeIdealSheafData (A.baseChangeImpl L f) hv'
      = (MaxContactCoverData.schemeIdealSheafData A hvImpl).comap
        (pullback.fst A.objSpec (specMapOfFieldHom A.base L f)) := by
    have : CharZero A.base := hvImpl.charZero
    have : AlgebraicGeometry.Smooth A.objSpec := hvImpl.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType A.objSpec := hvImpl.locallyOfFiniteType
    have : AlgebraicGeometry.Smooth (pullback.snd A.objSpec (specMapOfFieldHom A.base L f)) :=
      hv'.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd A.objSpec (specMapOfFieldHom A.base L f)) := hv'.locallyOfFiniteType
    exact balancedTunedSheaf_comap_of_isPullback hderiv A.base L f A.objSpec
      (pullback.snd A.objSpec (specMapOfFieldHom A.base L f))
      (pullback.fst A.objSpec (specMapOfFieldHom A.base L f))
      (IsPullback.of_hasPullback A.objSpec (specMapOfFieldHom A.base L f)) A.ideal A.mult
  have hkeyImpl :
      pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)
          ≫ MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv'
            ≫ pullback.fst A.objSpec (specMapOfFieldHom A.base L f)
        = pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)
          ≫ pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
              (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))
            ≫ MaxContactCoverData.coverMapImpl A hvImpl :=
    comp_comp_eq_comp_comp _ _ _ _ (coverBaseChangeMap A hvImpl L f) _ _ pullback.condition hcf
  have hI1 : (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').ideal
      = ((MaxContactCoverData.schemeIdealSheafData A hvImpl).comap
          (pullback.fst A.objSpec (specMapOfFieldHom A.base L f))).comap
        (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') := by
    rw [MaxContactCoverData.coverTriple_ideal, hT]
    exact rfl
  have hI2 : ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).ideal
      = ((MaxContactCoverData.schemeIdealSheafData A hvImpl).comap (MaxContactCoverData.coverMapImpl A hvImpl)).comap
        (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
          (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))) := by
    rw [MarkedIdealWithBoundary.baseChange_ideal, MaxContactCoverData.coverTriple_ideal]
    exact rfl
  have hE1 : (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').boundary
      = List.map (fun D => D.comap (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv'))
        (List.map (fun D => D.comap (pullback.fst A.objSpec (specMapOfFieldHom A.base L f)))
          A.boundary) := by
    rw [MaxContactCoverData.coverTriple_boundary, MarkedIdealWithBoundary.baseChange_boundary]
    exact rfl
  have hE2Impl : ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).boundary
      = List.map (fun D => D.comap
            (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
              (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))))
        (List.map (fun D => D.comap (MaxContactCoverData.coverMapImpl A hvImpl)) A.boundary) := by
    rw [MarkedIdealWithBoundary.baseChange_boundary, MaxContactCoverData.coverTriple_boundary]
    exact rfl
  have hsmImpl :
      pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)
          ≫ (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').objSpec
        = pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)
          ≫ ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L
              (coverBaseFieldHom A hvImpl L f)).objSpec :=
    comp_structureMorphism_eq_of_comp_eq _ _ _ _ _ _ _
      (MaxContactCoverData.coverTriple_structureMorphism (A.baseChangeImpl L f) hv') hcs pullback.condition
  have hideImpl :
      (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').ideal.comap
          (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f))
        = ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).ideal.comap
          (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)) :=
    comap_eq_comap_of_comp_eq _ _ _ _ _ _ _ _ _ hI1 hI2 hkeyImpl
  have hbdImpl :
      List.map
          (fun D => D.comap (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))
          (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').boundary
        = List.map
          (fun D => D.comap (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))
          ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).boundary :=
    map_comap_eq_map_comap_of_comp_eq _ _ _ _ _ _ _ _ _ hE1 hE2Impl hkeyImpl
  exact markedIdealWithBoundary_mk_congr_2 L (coverBaseChangeFiber A hvImpl L f hv') _ _ _ _
    (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').mult _ _ hsmImpl hideImpl hbdImpl

private theorem flat_fst_of_isPullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Flat b) : AlgebraicGeometry.Flat fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip hb

private theorem surjective_fst_of_isPullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Surjective b) : AlgebraicGeometry.Surjective fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq.flip hb

private theorem smooth_fst_of_isPullback_2 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Smooth b) : AlgebraicGeometry.Smooth fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip hb

private theorem isPullback_congr_hom {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd sndImpl : W ⟶ Y}
    {a a' : X ⟶ Z} {b : Y ⟶ Z} (h : CategoryTheory.IsPullback fst snd a b)
    (hs : sndImpl = snd) (ha : a = a') : CategoryTheory.IsPullback fst sndImpl a' b := by
  subst hs
  subst ha
  exact h

private theorem isPullback_coverBaseChangeMap (A : MarkedIdealWithBoundary.{u}) (hvImpl : A.IsAdmissibleImpl)
    (L : Type u) [Field L] (f : A.base →+* L) :
    CategoryTheory.IsPullback
      (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
        (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f)))
      (coverBaseChangeMap A hvImpl L f)
      (MaxContactCoverData.coverMapImpl A hvImpl)
      (pullback.fst A.objSpec (specMapOfFieldHom A.base L f)) := by
  have hfst : coverBaseChangeMap A hvImpl L f ≫ pullback.fst A.objSpec (specMapOfFieldHom A.base L f)
      = pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
          (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))
        ≫ MaxContactCoverData.coverMapImpl A hvImpl := pullback.lift_fst _ _ _
  have hsnd : coverBaseChangeMap A hvImpl L f ≫ pullback.snd A.objSpec (specMapOfFieldHom A.base L f)
      = pullback.snd (MaxContactCoverData.coverTriple A hvImpl).objSpec
          (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f)) :=
    pullback.lift_snd _ _ _
  refine CategoryTheory.IsPullback.of_bot ?_ hfst.symm
    (CategoryTheory.IsPullback.of_hasPullback A.objSpec (specMapOfFieldHom A.base L f))
  exact isPullback_congr_hom
    (CategoryTheory.IsPullback.of_hasPullback (MaxContactCoverData.coverTriple A hvImpl).objSpec
      (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f)))
    hsnd (coverTriple_structureMorphism_eq A hvImpl)

private theorem isAdmissible_withBoundary_singleton (S : MarkedIdealWithBoundary.{u}) (hV : S.IsAdmissibleImpl)
    (H : S.scheme.IdealSheafData) (hsnc : InStrictNormalCrossingPosition S.objSpec [H]) :
    (S.withBoundary [H]).IsAdmissibleImpl :=
  ⟨hV.charZero, hV.locallyOfFiniteType, hV.nonzeroOnComponents, hV.one_le_mult,
    hV.quasiCompactImpl, hV.smooth, hsnc⟩

private theorem isStrictPullback_descend_of_flat_surjective_cover
    {XAImpl XB XC XC' XCb XQ : Scheme.{u}}
    (hh : XB ⟶ XAImpl) (g : XC ⟶ XAImpl) (g' : XC' ⟶ XB) (p : XCb ⟶ XB) (pAImpl : XCb ⟶ XC)
    (q₁ : XQ ⟶ XC') (q₂ : XQ ⟶ XCb)
    (hfh : AlgebraicGeometry.Flat hh) (hfq : AlgebraicGeometry.Flat q₁)
    (hfg' : AlgebraicGeometry.Flat g')
    (hsq : AlgebraicGeometry.Surjective q₁) (hsg' : AlgebraicGeometry.Surjective g')
    (hsq1 : q₁ ≫ g' = q₂ ≫ p) (hsq2 : p ≫ hh = pAImpl ≫ g)
    (u : SequenceOfBlowups XQ) (sBImpl : SequenceOfBlowups XC') (sCb : SequenceOfBlowups XCb) (sAImpl : SequenceOfBlowups XC)
    (dA : SequenceOfBlowups XAImpl) (dBImpl : SequenceOfBlowups XB)
    (hX : IsStrictPullbackBlowupSeq q₁ u sBImpl) (hY : IsStrictPullbackBlowupSeq q₂ u sCb)
    (hZImpl : IsStrictPullbackBlowupSeq pAImpl sCb sAImpl)
    (hdA : IsStrictPullbackBlowupSeq g sAImpl dA) (hdB : IsStrictPullbackBlowupSeq g' sBImpl dBImpl) :
    IsStrictPullbackBlowupSeq hh dBImpl dA := by
  have := hfh
  have := hfq
  have := hfg'
  have := hsq
  have := hsg'
  have hfc : AlgebraicGeometry.Flat (q₁ ≫ g') := inferInstance
  have hscImpl : AlgebraicGeometry.Surjective (q₁ ≫ g') := inferInstance
  have M1Impl : IsStrictPullbackBlowupSeq (q₁ ≫ g') u dBImpl := hX.comp hdB
  have M2 : IsStrictPullbackBlowupSeq (q₂ ≫ (pAImpl ≫ g)) u dA := hY.comp (hZImpl.comp hdA)
  have hcomp : (q₁ ≫ g') ≫ hh = q₂ ≫ (pAImpl ≫ g) := by
    rw [hsq1, Category.assoc, hsq2]
  have M2' : IsStrictPullbackBlowupSeq ((q₁ ≫ g') ≫ hh) u dA := M2.congr_homImpl hcomp.symm
  have M3Impl : IsStrictPullbackBlowupSeq (q₁ ≫ g') u (dA.baseChangeImpl_2 hh) := M2'.baseChange_of_comp
  have heqv : dBImpl.IsomorphicImpl_2 (dA.baseChangeImpl_2 hh) := M1Impl.sizeBound M3Impl (SequenceOfBlowups.isomorphic_refl u)
  exact (isStrictPullbackSequenceOfBlowups_baseChange dA hh).of_isomorphic_pullback heqv.symm

private theorem isStrictPullbackBlowupSeq_coverTriple_baseChange
    (hderiv : DerivIdealSheafIterateCommBaseChange.{u}) (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u})
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (FamImpl : ℕ → PrincipalizationAssignment.{u}) (Bp : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (FamImpl j) Bp)
    (hinherit : IsBaseChangeInherited.{u} P)
    (hbcV : ValidBaseChange.{u}) (hbcO : OrderAtBaseChangeEq.{u}) (hbcA : MaxContactHypersurfaceBaseChange.{u})
    (A : MarkedIdealWithBoundary.{u}) (hvImpl : A.IsAdmissibleImpl) (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    (hflatImpl : AlgebraicGeometry.Flat (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
      (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))))
    (hHyp : MaxContactFunctoriality.OrderReductionHypotheses P A) (hHyp' : MaxContactFunctoriality.OrderReductionHypotheses P (A.baseChangeImpl L f))
    (hdimChart : ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).dim
      ≤ (A.baseChangeImpl L f).dim) :
    IsStrictPullbackBlowupSeq
      (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
        (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f)))
      (MaxContactReduction.reduceAlongHypersurface hinv (A.baseChangeImpl L f) (fun S' _ i => FamImpl i S')
        ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f))
        ((MaxContactCoverData.coverMaxContactIdeal A hvImpl).comap
          (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
            (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L
              (coverBaseFieldHom A hvImpl L f))))).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactCoverData.coverMarkedBlowupData A hvImpl hinv (MaxContactFunctoriality.lowerDimensionalFamily FamImpl A)).toSequenceOfBlowupsAux := by
  have := hflatImpl
  have hVC : (MaxContactCoverData.coverTriple A hvImpl).IsAdmissibleImpl :=
    BoundarySeparationByMaxContact.isAdmissible_coverTriple hstar P A hHyp
  have hVCb : ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).IsAdmissibleImpl :=
    hbcV (MaxContactCoverData.coverTriple A hvImpl) L (coverBaseFieldHom A hvImpl L f) hVC
  have hadm := hbcA (MaxContactCoverData.coverTriple A hvImpl) L (coverBaseFieldHom A hvImpl L f) hVC hVCb
    (MaxContactCoverData.coverMaxContactIdeal A hvImpl)
    (BoundarySeparationByMaxContact.isMaxContactHypersurface_coverMaxContactIdeal hstar P A hHyp)
    (BoundarySeparationByMaxContact.inStrictNormalCrossingPosition_coverMaxContactIdeal hstar P A hHyp)
  have hO' : ∀ x : ↥((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).scheme,
      orderAt ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).ideal x
        ≤ ((((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L
            (coverBaseFieldHom A hvImpl L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [hbcO (MaxContactCoverData.coverTriple A hvImpl) L (coverBaseFieldHom A hvImpl L f) hVC x]
    exact BoundarySeparationByMaxContact.orderAt_coverTriple_ideal_le_mult hstar P A hHyp _
  exact BoundaryLoopFieldBaseChange.isStrictPullbackBlowupSeq_reduceAlongHypersurface_baseChange hderiv hstar hinv P hmono FamImpl Bp hspec
    A (A.baseChangeImpl L f) hHyp.dim_prop hHyp'.dim_prop
    (MaxContactCoverData.coverTriple A hvImpl) hVC
    (BoundarySeparationByMaxContact.orderAt_coverTriple_ideal_le_mult hstar P A hHyp)
    (MaxContactOpenCover.krullDimSuccLeDim A hvImpl) L (coverBaseFieldHom A hvImpl L f) hVCb hO' hdimChart
    (MaxContactCoverData.coverMaxContactIdeal A hvImpl)
    (BoundarySeparationByMaxContact.isMaxContactHypersurface_coverMaxContactIdeal hstar P A hHyp)
    (BoundarySeparationByMaxContact.inStrictNormalCrossingPosition_coverMaxContactIdeal hstar P A hHyp)
    hadm.1 hadm.2 hinherit

theorem isStrictPullbackBlowupSeq_baseChange_of_cover
    (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hMC : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u}) (hAdm : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (hderiv : DerivIdealSheafIterateCommBaseChange.{u})
    (hbcV : ValidBaseChange.{u}) (hbcO : OrderAtBaseChangeEq.{u}) (hbcA : MaxContactHypersurfaceBaseChange.{u})
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (FamImpl : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (FamImpl j) B)
    (hinherit : IsBaseChangeInherited.{u} P)
    (hcff : MaxContactFunctoriality.CoverFaithfullyFlat.{u} P)
    (A : MarkedIdealWithBoundary.{u}) (hvImpl : A.IsAdmissibleImpl)
    (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst A.objSpec (specMapOfFieldHom A.base L f))]
    (hv' : (A.baseChangeImpl L f).IsAdmissibleImpl)
    (hHyp : MaxContactFunctoriality.OrderReductionHypotheses P A)
    (hHyp' : MaxContactFunctoriality.OrderReductionHypotheses P (A.baseChangeImpl L f))
    (hdimChart :
      ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).dim
        ≤ (A.baseChangeImpl L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)
        ≫ ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).objSpec))
    (hQdim : krullDimSucc (coverBaseChangeFiber A hvImpl L f hv') ≤ (A.baseChangeImpl L f).dim)
    (d : BlowupSequenceData A.scheme) (d' : BlowupSequenceData (A.baseChangeImpl L f).scheme)
    (hd : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl A hvImpl)
      (MaxContactCoverData.coverMarkedBlowupData A hvImpl hinv (MaxContactFunctoriality.lowerDimensionalFamily FamImpl A)).toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux)
    (hd' : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
      (MaxContactCoverData.coverMarkedBlowupData (A.baseChangeImpl L f) hv' hinv
        (MaxContactFunctoriality.lowerDimensionalFamily FamImpl (A.baseChangeImpl L f))).toSequenceOfBlowupsAux d'.toSequenceOfBlowupsAux) :
    IsStrictPullbackBlowupSeq (pullback.fst A.objSpec (specMapOfFieldHom A.base L f)) d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux := by
  have hfA : AlgebraicGeometry.Flat (pullback.fst A.objSpec (specMapOfFieldHom A.base L f)) :=
    inferInstance
  have hVCA : (MaxContactCoverData.coverTriple A hvImpl).IsAdmissibleImpl :=
    BoundarySeparationByMaxContact.isAdmissible_coverTriple hstar P A hHyp
  have hVC1 : (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').IsAdmissibleImpl :=
    BoundarySeparationByMaxContact.isAdmissible_coverTriple hstar P (A.baseChangeImpl L f) hHyp'
  have hVS2 : ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).IsAdmissibleImpl :=
    hbcV (MaxContactCoverData.coverTriple A hvImpl) L (coverBaseFieldHom A hvImpl L f) hVCA
  have hsqc := isPullback_coverBaseChangeMap A hvImpl L f
  have hfg : AlgebraicGeometry.Flat (MaxContactCoverData.coverMapImpl A hvImpl) :=
    MaxContactCoverData.flat_coverMap_of_isAdmissible A hvImpl
  have hsg : AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl A hvImpl) := (hcff A hHyp).1
  have hsmg : AlgebraicGeometry.Smooth (MaxContactCoverData.coverMapImpl A hvImpl) :=
    MaxContactCoverData.smooth_coverMap_of_isAdmissible A hvImpl
  have hfg' : AlgebraicGeometry.Flat (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') :=
    MaxContactCoverData.flat_coverMap_of_isAdmissible (A.baseChangeImpl L f) hv'
  have hsg' : AlgebraicGeometry.Surjective (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') :=
    (hcff (A.baseChangeImpl L f) hHyp').1
  have hsmg' : AlgebraicGeometry.Smooth (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') :=
    MaxContactCoverData.smooth_coverMap_of_isAdmissible (A.baseChangeImpl L f) hv'
  have hfpA : AlgebraicGeometry.Flat (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
      (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))) :=
    flat_fst_of_isPullback hsqc hfA
  have hfp : AlgebraicGeometry.Flat (coverBaseChangeMap A hvImpl L f) :=
    flat_fst_of_isPullback hsqc.flip hfg
  have hspImpl : AlgebraicGeometry.Surjective (coverBaseChangeMap A hvImpl L f) :=
    surjective_fst_of_isPullback hsqc.flip hsg
  have hsmp : AlgebraicGeometry.Smooth (coverBaseChangeMap A hvImpl L f) :=
    smooth_fst_of_isPullback_2 hsqc.flip hsmg
  have hbig : CategoryTheory.IsPullback
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f) :=
    CategoryTheory.IsPullback.of_hasPullback _ _
  have hfl1 := flat_fst_of_isPullback hbig hfp
  have hsu1 := surjective_fst_of_isPullback hbig hspImpl
  have hsm1 := smooth_fst_of_isPullback_2 hbig hsmp
  have hfl2 := flat_fst_of_isPullback hbig.flip hfg'
  have hsu2 := surjective_fst_of_isPullback hbig.flip hsg'
  have hsm2 := smooth_fst_of_isPullback_2 hbig.flip hsmg'
  have hT : LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      = LowerDimReductionPullback.pullbackTriple ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f))
        (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f)) :=
    pullbackAlong_coverBaseChangeFiber_eq hderiv A hvImpl L f hv'
  have hVQ2 : (LowerDimReductionPullback.pullbackTriple
      ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f))
      (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
        (coverBaseChangeMap A hvImpl L f))).IsAdmissibleImpl :=
    @OrderReduction.OrderReductionHypotheses_2.valid_pullbackAlong hinImpl
      ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)) hVS2
      (coverBaseChangeFiber A hvImpl L f hv')
      (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)
        ≫ ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).objSpec)
      (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      hsm2 hqc rfl
  have hVQ1 : (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
        (coverBaseChangeMap A hvImpl L f))).IsAdmissibleImpl := by
    rw [hT]
    exact hVQ2
  have hVbImpl : ((MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').withBoundary
      [MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv']).IsAdmissibleImpl :=
    isAdmissible_withBoundary_singleton (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
      hVC1 (MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv')
      (BoundarySeparationByMaxContact.inStrictNormalCrossingPosition_coverMaxContactIdeal hstar P (A.baseChangeImpl L f) hHyp')
  have hVQb := @OrderReduction.OrderReductionHypotheses_2.valid_pullbackAlong hinImpl
    ((MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').withBoundary
      [MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv']) hVbImpl
    (coverBaseChangeFiber A hvImpl L f hv')
    (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)
      ≫ (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').objSpec)
    (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
    hsm1 hVQ1.quasiCompactImpl rfl
  have hsncQ1 : InStrictNormalCrossingPosition
      (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))).objSpec
      [(MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))] := hVQb.sncImpl
  have hloftQ1 : AlgebraicGeometry.LocallyOfFiniteType
      (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))).objSpec := hVQ1.locallyOfFiniteType
  have hadmQ1 : IsMaxContactHypersurface
      (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))).base
      (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))).objSpec
      (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))).ideal
      (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))).mult
      ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
          (coverBaseChangeMap A hvImpl L f))) :=
    @hAdm (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').base inferInstance hVC1.charZero
      (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').scheme
      (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').objSpec hVC1.smooth
      hVC1.locallyOfFiniteType (coverBaseChangeFiber A hvImpl L f hv')
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      hsm1 hVQ1.locallyOfFiniteType
      (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').ideal
      (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv').mult hVC1.one_le_mult
      (MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv')
      (BoundarySeparationByMaxContact.isMaxContactHypersurface_coverMaxContactIdeal hstar P (A.baseChangeImpl L f) hHyp')
  have hadmQ2 := MaxContactFunctoriality.isMaxContactHypersurface_of_triple_eq hT.symm
    hVQ2.locallyOfFiniteType hVQ1.locallyOfFiniteType
    ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)))
    ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)))
    HEq.rfl hadmQ1
  have hsncQ2 := MaxContactFunctoriality.inStrictNormalCrossingPosition_of_triple_eq hT.symm
    [(MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))]
    [(MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))]
    HEq.rfl hsncQ1
  have hO2 : ∀ x : ↥((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).scheme,
      orderAt ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)).ideal x
        ≤ ((((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L
            (coverBaseFieldHom A hvImpl L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [hbcO (MaxContactCoverData.coverTriple A hvImpl) L (coverBaseFieldHom A hvImpl L f) hVCA x]
    exact BoundarySeparationByMaxContact.orderAt_coverTriple_ideal_le_mult hstar P A hHyp _
  have hadmS2 := hbcA (MaxContactCoverData.coverTriple A hvImpl) L (coverBaseFieldHom A hvImpl L f) hVCA hVS2
    (MaxContactCoverData.coverMaxContactIdeal A hvImpl)
    (BoundarySeparationByMaxContact.isMaxContactHypersurface_coverMaxContactIdeal hstar P A hHyp)
    (BoundarySeparationByMaxContact.inStrictNormalCrossingPosition_coverMaxContactIdeal hstar P A hHyp)
  have hX : IsStrictPullbackBlowupSeq
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      (MaxContactReduction.reduceAlongHypersurface hinv (A.baseChangeImpl L f) (fun S' _ i => FamImpl i S')
        (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
          (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))
        ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
          (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactCoverData.coverMarkedBlowupData (A.baseChangeImpl L f) hv' hinv
        (MaxContactFunctoriality.lowerDimensionalFamily FamImpl (A.baseChangeImpl L f))).toSequenceOfBlowupsAux :=
    @BoundarySeparationBaseChange.isStrictPullbackBlowupSeq_reduceAlongHypersurface hstar hinImpl hMC hAdm hinv P hmono FamImpl B hspec
      (A.baseChangeImpl L f) hHyp'.dim_prop
      (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv') hVC1
      (BoundarySeparationByMaxContact.orderAt_coverTriple_ideal_le_mult hstar P (A.baseChangeImpl L f) hHyp')
      (MaxContactOpenCover.krullDimSuccLeDim (A.baseChangeImpl L f) hv')
      (MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv')
      (BoundarySeparationByMaxContact.isMaxContactHypersurface_coverMaxContactIdeal hstar P (A.baseChangeImpl L f) hHyp')
      (BoundarySeparationByMaxContact.inStrictNormalCrossingPosition_coverMaxContactIdeal hstar P (A.baseChangeImpl L f) hHyp')
      (coverBaseChangeFiber A hvImpl L f hv')
      (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      hsm1 hfl1 hsu1 hVQ1 hQdim
      ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)))
      hadmQ1 hsncQ1
  have hY0Impl : IsStrictPullbackBlowupSeq
      (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      (MaxContactReduction.reduceAlongHypersurface hinv (A.baseChangeImpl L f) (fun S' _ i => FamImpl i S')
        (LowerDimReductionPullback.pullbackTriple ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f))
          (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))
        ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
          (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.reduceAlongHypersurface hinv (A.baseChangeImpl L f) (fun S' _ i => FamImpl i S')
        ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f))
        ((MaxContactCoverData.coverMaxContactIdeal A hvImpl).comap
          (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
            (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L
              (coverBaseFieldHom A hvImpl L f))))).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    @BoundarySeparationBaseChange.isStrictPullbackBlowupSeq_reduceAlongHypersurface hstar hinImpl hMC hAdm hinv P hmono FamImpl B hspec
      (A.baseChangeImpl L f) hHyp'.dim_prop
      ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f)) hVS2 hO2 hdimChart
      ((MaxContactCoverData.coverMaxContactIdeal A hvImpl).comap
        (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
          (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f))))
      hadmS2.1 hadmS2.2
      (coverBaseChangeFiber A hvImpl L f hv')
      (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
      hsm2 hfl2 hsu2 hVQ2 hQdim
      ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)))
      hadmQ2 hsncQ2
  have hEqSeq : (MaxContactReduction.reduceAlongHypersurface hinv (A.baseChangeImpl L f) (fun S' _ i => FamImpl i S')
        (LowerDimReductionPullback.pullbackTriple ((MaxContactCoverData.coverTriple A hvImpl).baseChangeImpl L (coverBaseFieldHom A hvImpl L f))
          (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))
        ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
          (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      = (MaxContactReduction.reduceAlongHypersurface hinv (A.baseChangeImpl L f) (fun S' _ i => FamImpl i S')
        (LowerDimReductionPullback.pullbackTriple (MaxContactCoverData.coverTriple (A.baseChangeImpl L f) hv')
          (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))
        ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
          (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
            (coverBaseChangeMap A hvImpl L f)))).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    eq_of_heq (MaxContactFunctoriality.reduceAlongHypersurface_toSequenceOfBlowups_heq hinv (A.baseChangeImpl L f)
      (fun S' _ i => FamImpl i S') hT.symm
      ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)))
      ((MaxContactCoverData.coverMaxContactIdeal (A.baseChangeImpl L f) hv').comap
        (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f)))
      HEq.rfl)
  have hY := hY0Impl.congr_sourceSeq hEqSeq
  have hZImpl := isStrictPullbackBlowupSeq_coverTriple_baseChange hderiv hstar hinv P hmono FamImpl B hspec hinherit
    hbcV hbcO hbcA A hvImpl L f hfpA hHyp hHyp' hdimChart
  exact isStrictPullback_descend_of_flat_surjective_cover (pullback.fst A.objSpec (specMapOfFieldHom A.base L f))
    (MaxContactCoverData.coverMapImpl A hvImpl) (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv')
    (coverBaseChangeMap A hvImpl L f)
    (pullback.fst (MaxContactCoverData.coverTriple A hvImpl).objSpec
      (specMapOfFieldHom (MaxContactCoverData.coverTriple A hvImpl).base L (coverBaseFieldHom A hvImpl L f)))
    (pullback.fst (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
    (pullback.snd (MaxContactCoverData.coverMapImpl (A.baseChangeImpl L f) hv') (coverBaseChangeMap A hvImpl L f))
    hfA hfl1 hfg' hsu1 hsg' pullback.condition hsqc.w.symm
    _ _ _ _ _ _ hX hY hZImpl hd hd'

private theorem isStrictPullback_of_eq_of_heq
    (hinv : ComapIsoInvariance.{u}) (FamImpl : ℕ → PrincipalizationAssignment.{u})
    {T₁ T₂ : MarkedIdealWithBoundary.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.IsAdmissibleImpl) (hv₂ : T₂.IsAdmissibleImpl) (d : BlowupSequenceData T₁.scheme)
    {Z : Scheme.{u}} (ψ : T₁.scheme ⟶ Z) (ψ' : T₂.scheme ⟶ Z) (hψ : HEq ψ ψ')
    (w : SequenceOfBlowups Z)
    (hcrit : ∀ e : BlowupSequenceData T₂.scheme,
      IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T₂ hv₂)
          (MaxContactCoverData.coverMarkedBlowupData T₂ hv₂ hinv
            (MaxContactFunctoriality.lowerDimensionalFamily FamImpl T₂)).toSequenceOfBlowupsAux e.toSequenceOfBlowupsAux →
        IsStrictPullbackBlowupSeq ψ' e.toSequenceOfBlowupsAux w)
    (hd : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl T₁ hv₁)
      (MaxContactCoverData.coverMarkedBlowupData T₁ hv₁ hinv
        (MaxContactFunctoriality.lowerDimensionalFamily FamImpl T₁)).toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) :
    IsStrictPullbackBlowupSeq ψ d.toSequenceOfBlowupsAux w := by
  subst hT
  have hContDiffAtIdentity_2 : ψ = ψ' := eq_of_heq hψ
  subst hContDiffAtIdentity_2
  exact hcrit d hd

theorem isStrictPullbackBlowupSeq_baseChange_withBoundary
    (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hMC : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u}) (hAdm : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (hderiv : DerivIdealSheafIterateCommBaseChange.{u})
    (hbcV : ValidBaseChange.{u}) (hbcO : OrderAtBaseChangeEq.{u}) (hbcA : MaxContactHypersurfaceBaseChange.{u})
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (FamImpl : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (FamImpl j) B)
    (hinherit : IsBaseChangeInherited.{u} P)
    (hsfImpl : MaxContactFunctoriality.MaxContactCoverProperties hinv P FamImpl)
    (hmdImpl : MaxContactFunctoriality.MarkingDescends hinv P FamImpl)
    (hcff : MaxContactFunctoriality.CoverFaithfullyFlat.{u} P)
    (htv : MaxContactFunctoriality.DropTrivialBoundaryAdmissible.{u})
    (htm : MaxContactFunctoriality.MarkedOfMarkedDropTrivialBoundary.{u})
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))]
    (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E')
    (hV' : ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl)
    (hP' : P ((T.baseChangeImpl L f).withBoundary E').dim)
    (hdimChart :
      ((MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T) (htv T hV)).baseChangeImpl L
          (coverBaseFieldHom (MaxContactReduction.dropTrivialBoundary T) (htv T hV) L (dropTrivialBoundaryBaseFieldHom T L f))).dim
        ≤ (T.baseChangeImpl L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (MaxContactCoverData.coverMapImpl ((MaxContactReduction.dropTrivialBoundary T).baseChangeImpl L (dropTrivialBoundaryBaseFieldHom T L f))
            (hbcV (MaxContactReduction.dropTrivialBoundary T) L (dropTrivialBoundaryBaseFieldHom T L f) (htv T hV)))
          (coverBaseChangeMap (MaxContactReduction.dropTrivialBoundary T) (htv T hV) L (dropTrivialBoundaryBaseFieldHom T L f))
        ≫ ((MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T) (htv T hV)).baseChangeImpl L
            (coverBaseFieldHom (MaxContactReduction.dropTrivialBoundary T) (htv T hV) L (dropTrivialBoundaryBaseFieldHom T L f))).objSpec))
    (hQdim : krullDimSucc
        (coverBaseChangeFiber (MaxContactReduction.dropTrivialBoundary T) (htv T hV) L (dropTrivialBoundaryBaseFieldHom T L f)
          (hbcV (MaxContactReduction.dropTrivialBoundary T) L (dropTrivialBoundaryBaseFieldHom T L f) (htv T hV)))
      ≤ (T.baseChangeImpl L f).dim) :
    IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (MaxContactFunctoriality.maxContactPrincipalization hinv FamImpl ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv FamImpl T).toSequenceOfBlowups := by
  have hordImpl : ∀ y : ↥(T.baseChangeImpl L f).scheme,
      orderAt (T.baseChangeImpl L f).ideal y
        = orderAt T.ideal ((pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) y) :=
    hbcO T L f hV
  have hValuationIdentityIdentity : ∀ x : ↥((T.baseChangeImpl L f).withBoundary E').scheme,
      orderAt ((T.baseChangeImpl L f).withBoundary E').ideal x
        ≤ ((((T.baseChangeImpl L f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    exact (hordImpl x).le.trans (hO _)
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have h1 : (MaxContactFunctoriality.maxContactPrincipalization hinv FamImpl T).length = 0 :=
      MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv P FamImpl T hV hP hO hemp
    have hemp' : orderAtLeastLocus ((T.baseChangeImpl L f).withBoundary E').ideal
        ((T.baseChangeImpl L f).withBoundary E').mult = ∅ :=
      orderAtLeastLocus_baseChange_eq_empty T L f hordImpl hemp
    have h2 : (MaxContactFunctoriality.maxContactPrincipalization hinv FamImpl
        ((T.baseChangeImpl L f).withBoundary E')).length = 0 :=
      MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv P FamImpl
        ((T.baseChangeImpl L f).withBoundary E') hV' hP' hValuationIdentityIdentity hemp'
    exact IsStrictPullbackBlowupSeq.of_length_zeroImpl
      (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (MaxContactFunctoriality.maxContactPrincipalization hinv FamImpl ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv FamImpl T).toSequenceOfBlowups h2 h1
  · have hHypT : MaxContactFunctoriality.OrderReductionHypotheses P T :=
      ⟨hP, hO, Set.nonempty_iff_ne_empty.mpr hemp, hV⟩
    have hHypT' : MaxContactFunctoriality.OrderReductionHypotheses P ((T.baseChangeImpl L f).withBoundary E') := by
      have hsurjfst := surjective_baseChange_fst T L f
      refine ⟨hP', hValuationIdentityIdentity, ?_, hV'⟩
      by_contra hcon
      exact hemp (orderAtLeastLocus_eq_empty_of_comap_eq_empty
        (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) T.ideal T.mult
        (Set.not_nonempty_iff_eq_empty.mp hcon))
    obtain ⟨d, hd, hmainImpl⟩ :=
      MaxContactFunctoriality.exists_isStrictPullback_cover_dropTrivialBoundary hsfImpl hmdImpl htv htm T hHypT
    obtain ⟨d', hd', hmain'⟩ :=
      MaxContactFunctoriality.exists_isStrictPullback_cover_dropTrivialBoundary hsfImpl hmdImpl htv htm
        ((T.baseChangeImpl L f).withBoundary E') hHypT'
    rw [hmainImpl, hmain']
    have hT : MaxContactReduction.dropTrivialBoundary ((T.baseChangeImpl L f).withBoundary E')
        = (MaxContactReduction.dropTrivialBoundary T).baseChangeImpl L (dropTrivialBoundaryBaseFieldHom T L f) :=
      dropTrivialBoundary_withBoundary_baseChange T L f E' hE
    have hflatImpl : AlgebraicGeometry.Flat
        (pullback.fst (MaxContactReduction.dropTrivialBoundary T).objSpec
          (specMapOfFieldHom (MaxContactReduction.dropTrivialBoundary T).base L (dropTrivialBoundaryBaseFieldHom T L f))) :=
      inferInstanceAs
        (AlgebraicGeometry.Flat (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)))
    have hHypBC : MaxContactFunctoriality.OrderReductionHypotheses P
        ((MaxContactReduction.dropTrivialBoundary T).baseChangeImpl L (dropTrivialBoundaryBaseFieldHom T L f)) := by
      rw [← hT]
      exact hHypT'.maxContactFunctorialityDropTrivial htv
    refine isStrictPullback_of_eq_of_heq hinv FamImpl hT ((hHypT'.maxContactFunctorialityDropTrivial htv).valid)
      (hbcV (MaxContactReduction.dropTrivialBoundary T) L (dropTrivialBoundaryBaseFieldHom T L f) (htv T hV)) d'
      (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) HEq.rfl d.toSequenceOfBlowupsAux ?_ hd'
    intro e he
    exact isStrictPullbackBlowupSeq_baseChange_of_cover hstar hinImpl hMC hAdm hderiv hbcV hbcO hbcA hinv P
      hmono FamImpl B hspec hinherit hcff (MaxContactReduction.dropTrivialBoundary T) (htv T hV) L (dropTrivialBoundaryBaseFieldHom T L f)
      (hbcV (MaxContactReduction.dropTrivialBoundary T) L (dropTrivialBoundaryBaseFieldHom T L f) (htv T hV))
      (hHypT.maxContactFunctorialityDropTrivial htv) hHypBC hdimChart hqc hQdim d e hd he

theorem OrderReductionFieldBaseChange_2
    (hstar : _root_.FunctorialResolution.MaxContactCoverProperties.{u}) (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (hMC : BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u}) (hAdm : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u})
    (hderiv : DerivIdealSheafIterateCommBaseChange.{u})
    (hbcV : ValidBaseChange.{u}) (hbcO : OrderAtBaseChangeEq.{u}) (hbcA : MaxContactHypersurfaceBaseChange.{u})
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (FamImpl : ℕ → PrincipalizationAssignment.{u}) (B : PrincipalizationAssignment.{u})
    (hspec : ∀ j : ℕ, IsBoundaryDivisorReduction P j (FamImpl j) B)
    (hinherit : IsBaseChangeInherited.{u} P)
    (hsfImpl : MaxContactFunctoriality.MaxContactCoverProperties hinv P FamImpl)
    (hdfImpl : MaxContactFunctoriality.DescentHypotheses hinv P FamImpl B)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))]
    (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E')
    (hV' : ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl)
    (hP' : P ((T.baseChangeImpl L f).withBoundary E').dim)
    (hdimChart :
      ((MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T)
            (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl T hV)).baseChangeImpl L
          (coverBaseFieldHom (MaxContactReduction.dropTrivialBoundary T)
            (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl T hV) L (dropTrivialBoundaryBaseFieldHom T L f))).dim
        ≤ (T.baseChangeImpl L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (MaxContactCoverData.coverMapImpl ((MaxContactReduction.dropTrivialBoundary T).baseChangeImpl L (dropTrivialBoundaryBaseFieldHom T L f))
            (hbcV (MaxContactReduction.dropTrivialBoundary T) L (dropTrivialBoundaryBaseFieldHom T L f)
              (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl T hV)))
          (coverBaseChangeMap (MaxContactReduction.dropTrivialBoundary T)
            (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl T hV) L (dropTrivialBoundaryBaseFieldHom T L f))
        ≫ ((MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T)
              (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl T hV)).baseChangeImpl L
            (coverBaseFieldHom (MaxContactReduction.dropTrivialBoundary T)
              (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl T hV) L
              (dropTrivialBoundaryBaseFieldHom T L f))).objSpec))
    (hQdim : krullDimSucc
        (coverBaseChangeFiber (MaxContactReduction.dropTrivialBoundary T)
          (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl T hV) L (dropTrivialBoundaryBaseFieldHom T L f)
          (hbcV (MaxContactReduction.dropTrivialBoundary T) L (dropTrivialBoundaryBaseFieldHom T L f)
            (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl T hV)))
      ≤ (T.baseChangeImpl L f).dim) :
    IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (MaxContactFunctoriality.maxContactPrincipalization hinv FamImpl ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv FamImpl T).toSequenceOfBlowups := by
  exact isStrictPullbackBlowupSeq_baseChange_withBoundary hstar hinImpl hMC hAdm hderiv hbcV hbcO hbcA hinv P hmono
    FamImpl B hspec hinherit hsfImpl (MaxContactFunctoriality.markingDescends_2 hdfImpl)
    (MaxContactFunctoriality.coverFaithfullyFlat_2 hdfImpl)
    (MaxContactFunctoriality.dropTrivialBoundaryAdmissible hdfImpl)
    (MaxContactFunctoriality.markedOfMarkedDropTrivialBoundary hdfImpl)
    T hV hP hO L f E' hE hV' hP' hdimChart hqc hQdim

end OrderReductionFieldBaseChange

end FunctorialResolution

end
