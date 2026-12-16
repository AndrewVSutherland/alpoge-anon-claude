import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.FieldBaseChangeCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.InducedSubschemePullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MonomialPrincipalization.FieldExtensionBaseChange
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialOrderReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.IntersectionComponentsFlatBaseChange
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

namespace DivisorReduction

private theorem smooth_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Smooth g := inferInstance

private theorem surjective_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Surjective g := inferInstance

private theorem comapIdentity_21 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (I : X.IdealSheafData) : I.comap a = I.comap b := by
  rw [h]

private theorem map_comap_map_comap_eq_map_comap_comp {X Y W : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ X)
    (M : List X.IdealSheafData) :
    List.map (fun D : Y.IdealSheafData => D.comap a)
        (List.map (fun D : X.IdealSheafData => D.comap b) M)
      = List.map (fun D : X.IdealSheafData => D.comap (a ≫ b)) M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [← Scheme.IdealSheafData.comap_comp, ih]

private theorem map_comap_congr {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a) M
      = List.map (fun D : X.IdealSheafData => D.comap b) M := by
  rw [h]

private theorem markedIdealWithBoundarySame {X : Scheme.{u}} {A B B' : List X.IdealSheafData}
    (h : MarkedIdealWithBoundary.SameNontrivialBoundary A B) (hB : B = B') : MarkedIdealWithBoundary.SameNontrivialBoundary A B' :=
  hB ▸ h

private theorem isPullback_subschemeMapOfComap_comp_structureMorphism (T : MarkedIdealWithBoundary.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] (f : T.base →+* K)
    (Z : (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hZImpl : Z = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f)) :
    IsPullback (subschemeMapOfComap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩) Z hZImpl)
      (Z.subschemeι ≫ (T.baseChangeImpl K f).objSpec)
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.objSpec)
      (specMapOfFieldHom T.base K f) := by
  have h2 : IsPullback (fieldBaseChangeProjection T K f) ((T.baseChangeImpl K f).objSpec) T.objSpec
      (specMapOfFieldHom T.base K f) := IsPullback.of_hasPullback _ _
  exact (isPullbackSubschemeMapOfComap _ _ (fieldBaseChangeProjection T K f)
    (T.boundary.get ⟨j, hj⟩) Z hZImpl).paste_vert h2

theorem subschemeEqDivisorPullbackMap (T : MarkedIdealWithBoundary.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData) (hjE : j < E'.length)
    (hgetImpl : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.baseChangeImpl K f).scheme.IdealSheafData)
    (schemeIdealSheafData_4 : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hComapIdentity_6 : I₀' = I₀.comap (fieldBaseChangeProjection T K f))
    (markedIdealWithBoundarySame_5 : MarkedIdealWithBoundary.SameNontrivialBoundary (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))
      (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))) :
    ∃ (E'' : List ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).scheme.IdealSheafData)
      (e : (E'.get ⟨j, hjE⟩).subscheme ⟶ ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).scheme),
      AlgebraicGeometry.Smooth e ∧
      AlgebraicGeometry.Surjective e ∧
      MarkedIdealWithBoundary.SameNontrivialBoundary E'' ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).boundary ∧
      e ≫ CategoryTheory.Limits.pullback.fst (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
            (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f) =
          divisorPullbackMap T j hj I₀ E₀ (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
            (E'.get ⟨j, hjE⟩) hgetImpl ∧
      e ≫ (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').objSpec =
          (E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec ∧
      MarkedIdealWithBoundary.SameNontrivialBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)))
        (List.map (fun D => D.comap e) E'') ∧
      (((T.baseChangeImpl K f).subst (E'.get ⟨j, hjE⟩).subscheme
            ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec)
            (I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
              (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)))).IsAdmissibleImpl →
          (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').IsAdmissibleImpl) ∧
      (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').dim =
        ((T.baseChangeImpl K f).subst (E'.get ⟨j, hjE⟩).subscheme
            ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec)
            (I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
              (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)))).dim := by
  classical
  subst hComapIdentity_6
  have hsq : IsPullback
      (subschemeMapOfComap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hgetImpl)
      ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec)
      (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
      (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f) :=
    isPullback_subschemeMapOfComap_comp_structureMorphism T j hj K f (E'.get ⟨j, hjE⟩) hgetImpl
  have hQ : IsPullback
      (CategoryTheory.Limits.pullback.fst (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
        (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f))
      (CategoryTheory.Limits.pullback.snd (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
        (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f))
      (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
      (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨eeImpl, hfst, hsnd, hinv1, hinv2⟩ :
      ∃ eeImpl : _ ≅ _,
        eeImpl.hom ≫ CategoryTheory.Limits.pullback.fst (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
              (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f) =
            subschemeMapOfComap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hjE⟩) hgetImpl ∧
          eeImpl.hom ≫ CategoryTheory.Limits.pullback.snd (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
              (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f) =
            (E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec ∧
          eeImpl.inv ≫ subschemeMapOfComap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hjE⟩) hgetImpl =
            CategoryTheory.Limits.pullback.fst (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
              (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f) ∧
          eeImpl.inv ≫ ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) =
            CategoryTheory.Limits.pullback.snd (restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
              (specMapOfFieldHom (restrictToBoundaryDivisor T j hj I₀ E₀).base K f) :=
    ⟨hsq.isoIsPullback _ _ hQ, hsq.isoIsPullback_hom_fst _ _ hQ,
      hsq.isoIsPullback_hom_snd _ _ hQ, hsq.isoIsPullback_inv_fst _ _ hQ,
      hsq.isoIsPullback_inv_snd _ _ hQ⟩
  have hlbc : divisorPullbackMap T j hj I₀ E₀ (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hjE⟩) hgetImpl
      = subschemeMapOfComap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
          (E'.get ⟨j, hjE⟩) hgetImpl := rfl
  have hbe := markedIdealWithBoundaryGtComap_2 (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, hjE⟩) hgetImpl (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)) markedIdealWithBoundarySame_5
  refine ⟨List.map (fun D : (E'.get ⟨j, hjE⟩).subscheme.IdealSheafData => D.comap eeImpl.inv)
      (List.map (fun D : (T.baseChangeImpl K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, hjE⟩).subschemeι) (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))),
      eeImpl.hom, ?_, ?_, ?_, hfst.trans hlbc.symm, hsnd, ?_, ?_,
      krullDimSucc_eq_of_iso eeImpl.symm⟩
  · exact smooth_of_isIso eeImpl.hom
  · exact surjective_of_isIso eeImpl.hom
  · exact markedIdealWithBoundarySame (MarkedIdealWithBoundary.SameNontrivialBoundary.comapSubmodule eeImpl.inv hbe)
      (((map_comap_map_comap_eq_map_comap_comp eeImpl.inv (subschemeMapOfComap (fieldBaseChangeProjection T K f)
            (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hgetImpl) _).trans
          (map_comap_congr hinv1 _)).trans
        (MarkedIdealWithBoundary.baseChange_boundary (restrictToBoundaryDivisor T j hj I₀ E₀) K f).symm)
  · exact markedIdealWithBoundarySame (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _)
      (((map_comap_map_comap_eq_map_comap_comp eeImpl.hom eeImpl.inv _).trans
          (map_comap_congr eeImpl.hom_inv_id _)).trans (list_map_comap_id _ _)).symm
  · intro hS
    have hvalImpl := isAdmissible_comap_of_iso eeImpl.symm
      ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec)
      ((I₀.comap (fieldBaseChangeProjection T K f)).comap (E'.get ⟨j, hjE⟩).subschemeι) T.mult
      (List.map (fun D : (T.baseChangeImpl K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, hjE⟩).subschemeι) (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))) hS
    have hp : eeImpl.symm.hom ≫ ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec)
        = ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).objSpec := hinv2
    have s1 : (I₀.comap (fieldBaseChangeProjection T K f)).comap (E'.get ⟨j, hjE⟩).subschemeι
        = (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
            (subschemeMapOfComap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, hjE⟩) hgetImpl) :=
      (comap_subschemeMapOfComap (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, hjE⟩) hgetImpl I₀).symm
    have hI : ((I₀.comap (fieldBaseChangeProjection T K f)).comap
          (E'.get ⟨j, hjE⟩).subschemeι).comap eeImpl.symm.hom
        = ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).ideal :=
      (congrArg (fun J : (E'.get ⟨j, hjE⟩).subscheme.IdealSheafData => J.comap eeImpl.symm.hom)
          s1).trans
        (((Scheme.IdealSheafData.comap_comp _ eeImpl.symm.hom _).symm.trans
            (comapIdentity_21 hinv1 _)).trans
          (MarkedIdealWithBoundary.baseChange_ideal (restrictToBoundaryDivisor T j hj I₀ E₀) K f).symm)
    exact isAdmissible_congr hp hI rfl rfl hvalImpl

end DivisorReduction

end FunctorialResolution
