import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

structure SmoothCenterBlowup {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : Type (u + 1) where
  center : X.IdealSheafData
  center_smooth : AlgebraicGeometry.Smooth (center.subschemeι ≫ p)
  center_snc : HasStrictNormalCrossingsWith p center E
  ideal_vanishes : VanishesAlong I center
  obj : Scheme.{u}
  map : obj ⟶ X
  isBlowup : IsBlowupAlongIdealSheaf map center
  idealUp : obj.IdealSheafData
  hCenterEqComap : idealSheafData map center * idealUp = I.comap map

namespace SmoothCenterBlowup

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def objSpec (s : SmoothCenterBlowup p I E) : s.obj ⟶ Spec (CommRingCat.of k) := s.map ≫ p

theorem structureMorphism_eq (s : SmoothCenterBlowup p I E) : s.objSpec = s.map ≫ p := rfl

def exceptionalDivisor (s : SmoothCenterBlowup p I E) : s.obj.IdealSheafData :=
  idealSheafData s.map s.center

theorem exceptionalIdeal_eq (s : SmoothCenterBlowup p I E) : s.exceptionalDivisor = s.center.comap s.map := rfl

def boundaryImpl (s : SmoothCenterBlowup p I E) : List s.obj.IdealSheafData :=
  E.map (strictTransform s.map s.center) ++ [s.exceptionalDivisor]

theorem boundary_eq (s : SmoothCenterBlowup p I E) :
    s.boundaryImpl = E.map (strictTransform s.map s.center) ++ [s.exceptionalDivisor] := rfl

theorem centerIdealUp (s : SmoothCenterBlowup p I E) :
    ComapCondition s.map s.center I s.idealUp := s.hCenterEqComap

end SmoothCenterBlowup

structure IdealBlowupSequence {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) extends SequenceOfBlowups X where
  ideal : ∀ i : ℕ, (toSequenceOfBlowups.schemeAt i).IdealSheafData
  boundary : ∀ i : ℕ, List (toSequenceOfBlowups.schemeAt i).IdealSheafData
  ideal_zero : ideal 0 = I.comap (toSequenceOfBlowups.objSpec 0)
  boundary_zero : boundary 0 = E.map (fun D => D.comap (toSequenceOfBlowups.objSpec 0))
  center_smooth : ∀ i, i < toSequenceOfBlowups.length →
    AlgebraicGeometry.Smooth
      ((toSequenceOfBlowups.center i).subschemeι ≫ toSequenceOfBlowups.objSpec i ≫ p)
  center_snc : ∀ i, i < toSequenceOfBlowups.length →
    HasStrictNormalCrossingsWith (toSequenceOfBlowups.objSpec i ≫ p) (toSequenceOfBlowups.center i) (boundary i)
  ideal_vanishes : ∀ i, i < toSequenceOfBlowups.length →
    VanishesAlong (ideal i) (toSequenceOfBlowups.center i)
  ideal_succ : ∀ i, i < toSequenceOfBlowups.length →
    idealSheafData (toSequenceOfBlowups.transitionMapSucc i) (toSequenceOfBlowups.center i) * ideal (i + 1) =
      (ideal i).comap (toSequenceOfBlowups.transitionMapSucc i)
  boundary_succ : ∀ i, i < toSequenceOfBlowups.length →
    boundary (i + 1) =
      (boundary i).map (strictTransform (toSequenceOfBlowups.transitionMapSucc i) (toSequenceOfBlowups.center i)) ++
        [idealSheafData (toSequenceOfBlowups.transitionMapSucc i) (toSequenceOfBlowups.center i)]

namespace IdealBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def structureMorphism (s : IdealBlowupSequence p I E) (i : ℕ) :
    s.toSequenceOfBlowups.schemeAt i ⟶ Spec (CommRingCat.of k) :=
  s.toSequenceOfBlowups.objSpec i ≫ p

theorem structureMorphism_def (s : IdealBlowupSequence p I E) (i : ℕ) :
    s.structureMorphism i = s.toSequenceOfBlowups.objSpec i ≫ p := rfl

theorem algebraicGeometrySmooth_3 (s : IdealBlowupSequence p I E) (i : ℕ) (h : i < s.toSequenceOfBlowups.length) :
    AlgebraicGeometry.Smooth ((s.toSequenceOfBlowups.center i).subschemeι ≫ s.structureMorphism i) :=
  s.center_smooth i h

theorem hasStrictNormalCrossingsWith_center (s : IdealBlowupSequence p I E) (i : ℕ) (h : i < s.toSequenceOfBlowups.length) :
    HasStrictNormalCrossingsWith (s.structureMorphism i) (s.toSequenceOfBlowups.center i) (s.boundary i) :=
  s.center_snc i h

def exceptionalDivisor (s : IdealBlowupSequence p I E) (i : ℕ) : (s.toSequenceOfBlowups.schemeAt (i + 1)).IdealSheafData :=
  idealSheafData (s.toSequenceOfBlowups.transitionMapSucc i) (s.toSequenceOfBlowups.center i)

theorem exceptionalIdeal_eq (s : IdealBlowupSequence p I E) (i : ℕ) :
    s.exceptionalDivisor i = (s.toSequenceOfBlowups.center i).comap (s.toSequenceOfBlowups.transitionMapSucc i) := rfl

theorem transitionMapSuccCenter (s : IdealBlowupSequence p I E) (i : ℕ)
    (h : i < s.toSequenceOfBlowups.length) :
    ComapCondition (s.toSequenceOfBlowups.transitionMapSucc i) (s.toSequenceOfBlowups.center i)
      (s.ideal i) (s.ideal (i + 1)) :=
  s.ideal_succ i h

theorem boundaryIdentity (s : IdealBlowupSequence p I E) (i : ℕ) (h : i < s.toSequenceOfBlowups.length) :
    s.boundary (i + 1) =
      (s.boundary i).map
          (strictTransform (s.toSequenceOfBlowups.transitionMapSucc i) (s.toSequenceOfBlowups.center i)) ++
        [s.exceptionalDivisor i] :=
  s.boundary_succ i h

def lastIdeal (s : IdealBlowupSequence p I E) :
    (s.toSequenceOfBlowups.schemeAt s.toSequenceOfBlowups.length).IdealSheafData :=
  s.ideal s.toSequenceOfBlowups.length

theorem lastIdeal_eq (s : IdealBlowupSequence p I E) :
    s.lastIdeal = s.ideal s.toSequenceOfBlowups.length := rfl

def lastBoundary (s : IdealBlowupSequence p I E) :
    List (s.toSequenceOfBlowups.schemeAt s.toSequenceOfBlowups.length).IdealSheafData :=
  s.boundary s.toSequenceOfBlowups.length

theorem lastBoundary_eq (s : IdealBlowupSequence p I E) :
    s.lastBoundary = s.boundary s.toSequenceOfBlowups.length := rfl

def IsResolution (s : IdealBlowupSequence p I E) : Prop := s.lastIdeal = ⊤

theorem isResolution_iff (s : IdealBlowupSequence p I E) : s.IsResolution ↔ s.lastIdeal = ⊤ := Iff.rfl

end IdealBlowupSequence

end FunctorialResolution
