import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped Classical

noncomputable section

namespace FunctorialResolution

namespace MaxContactReduction

def emptyMarkedSeq (T : MarkedIdealWithBoundary.{u}) : T.SequenceOfBlowups_2 :=
  (emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary).toMarkedSequenceOfBlowups

def IsMaxContactCoord (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : EtaleChart p U n) (j : Fin n) : Prop :=
  c.coordIdeal {j} ≤ restrictIdeal (maxContactIdeal k p I m) U

structure FiniteOpenCoverWithIdeals (T : MarkedIdealWithBoundary.{u}) : Type (u + 1) where
  idx : Type u
  finiteIdx : Finite idx
  opensImpl : idx → T.scheme.Opens
  localIdeal : (i : idx) → (opensImpl i).toScheme.IdealSheafData

instance instFiniteCoverIdx {T : MarkedIdealWithBoundary.{u}} (D : FiniteOpenCoverWithIdeals T) : Finite D.idx :=
  D.finiteIdx

structure IsMaxContactCover (T : MarkedIdealWithBoundary.{u}) (D : FiniteOpenCoverWithIdeals T)
    (hft : LocallyOfFiniteType T.objSpec) (W : T.scheme.IdealSheafData) (μ : ℕ) : Prop where
  covers : iSup D.opensImpl = ⊤
  isAffine : ∀ i : D.idx, IsAffineOpen (D.opensImpl i)
  dichotomy : ∀ i : D.idx,
    (Disjoint (orderAtLeastLocus W μ) ((D.opensImpl i : T.scheme.Opens) : Set ↥T.scheme) ∧
      D.localIdeal i = ⊤) ∨
    (∃ (n : ℕ) (c : EtaleChart T.objSpec (D.opensImpl i) n) (j : Fin n),
      D.localIdeal i = c.coordIdeal {j} ∧
        @IsMaxContactCoord T.base _ T.scheme T.objSpec hft W μ (D.opensImpl i) n c j)

def trivialCover (T : MarkedIdealWithBoundary.{u}) : FiniteOpenCoverWithIdeals T where
  idx := PUnit.{u + 1}
  finiteIdx := inferInstance
  opensImpl := fun _ => ⊤
  localIdeal := fun _ => ⊤

def maxContactCover (T : MarkedIdealWithBoundary.{u}) (hft : LocallyOfFiniteType T.objSpec)
    (W : T.scheme.IdealSheafData) (μ : ℕ) : FiniteOpenCoverWithIdeals T :=
  if h : ∃ D : FiniteOpenCoverWithIdeals T, IsMaxContactCover T D hft W μ then h.choose else trivialCover T

def FiniteOpenCoverWithIdeals.disjointUnionImpl {T : MarkedIdealWithBoundary.{u}} (D : FiniteOpenCoverWithIdeals T) : Scheme.{u} :=
  sigmaOpensImpl T.scheme D.opensImpl

def FiniteOpenCoverWithIdeals.disjointUnionMap {T : MarkedIdealWithBoundary.{u}} (D : FiniteOpenCoverWithIdeals T) : D.disjointUnionImpl ⟶ T.scheme :=
  sigmaOpensDesc T.scheme D.opensImpl

def FiniteOpenCoverWithIdeals.ι {T : MarkedIdealWithBoundary.{u}} (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    (D.opensImpl i).toScheme ⟶ D.disjointUnionImpl :=
  Sigma.ι (fun i => (D.opensImpl i).toScheme) i

def FiniteOpenCoverWithIdeals.iInfImageIdeal {T : MarkedIdealWithBoundary.{u}} (D : FiniteOpenCoverWithIdeals T) : D.disjointUnionImpl.IdealSheafData :=
  ⨅ i : D.idx, imageIdealSheaf (D.ι i) (D.localIdeal i)

def FiniteOpenCoverWithIdeals.lowerTriple {T : MarkedIdealWithBoundary.{u}} (D : FiniteOpenCoverWithIdeals T) (W : T.scheme.IdealSheafData)
    (μ : ℕ) : MarkedIdealWithBoundary.{u} where
  base := T.base
  instField := T.instField
  scheme := D.disjointUnionImpl
  objSpec := D.disjointUnionMap ≫ T.objSpec
  ideal := W.comap D.disjointUnionMap
  mult := μ
  boundary := T.boundary.map (fun Dv => Dv.comap D.disjointUnionMap)

section PrimeNeZeroCondition_59

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def iteratedStrictTransform (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) :
    (i : ℕ) → (s.obj i).IdealSheafData
  | 0 => H.comap s.isoZero.hom
  | i + 1 => strictTransform (s.map i) (s.center i) (iteratedStrictTransform s H i)

theorem iteratedStrictTransform_zero_2 (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) :
    iteratedStrictTransform s H 0 = H.comap s.isoZero.hom := rfl

theorem iteratedStrictTransform_succ (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) (i : ℕ) :
    iteratedStrictTransform s H (i + 1) =
      strictTransform (s.map i) (s.center i) (iteratedStrictTransform s H i) := rfl

def strictTransformAtLength (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) :
    (s.obj s.length).IdealSheafData :=
  iteratedStrictTransform s H s.length

theorem strictTransformAtLength_eq (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) :
    strictTransformAtLength s H = iteratedStrictTransform s H s.length := rfl

def asMarkedData (s : MarkedBlowupSequenceData p I m E) (d : BlowupSequenceData (s.obj s.length)) :
    Option (MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) then
    some (d.toMarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def concatOfIsMarked (hinv : ComapIsoInvariance.{u}) (s : MarkedBlowupSequenceData p I m E)
    (d : BlowupSequenceData (s.obj s.length)) : MarkedBlowupSequenceData p I m E :=
  match asMarkedData s d with
  | some t => s.appendImpl t hinv
  | none => s

end PrimeNeZeroCondition_59

def tunedIdeal (S : MarkedIdealWithBoundary.{u}) (hft : LocallyOfFiniteType S.objSpec) :
    S.scheme.IdealSheafData :=
  @balancedTunedSheaf S.base _ _ S.scheme S.objSpec hft S.ideal S.mult

def tunedTriple (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : MarkedIdealWithBoundary.{u} where
  base := S.base
  instField := S.instField
  scheme := s.obj s.length
  objSpec := s.proj s.length ≫ S.objSpec
  ideal :=
    @balancedTunedSheaf S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.objSpec) hft
      (s.ideal s.length) S.mult
  mult := tuningExponent S.mult
  boundary := extra ++ (s.boundary s.length).drop keep

def markedBlowupSequenceDataObjSpec (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2)
    (S : MarkedIdealWithBoundary.{u}) (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (nImpl : ℕ) :
    MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary :=
  if hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec) then
    if hdim : (tunedTriple S s hft extra keep).dim ≤ T.dim then
      concatOfIsMarked hinv s
        (BlowupSequenceData.ofSequenceOfBlowups (rc (tunedTriple S s hft extra keep) hdim nImpl).toSequenceOfBlowups)
    else s
  else s

def separateBoundary (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (S : MarkedIdealWithBoundary.{u}) :
    ℕ → MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary
  | 0 => emptyMarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary
  | j + 1 => markedBlowupSequenceDataObjSpec hinv T rc S (separateBoundary hinv T rc S j) [] 0 j

def reduceAlongHypersurface (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (S : MarkedIdealWithBoundary.{u})
    (H : S.scheme.IdealSheafData) : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary :=
  markedBlowupSequenceDataObjSpec hinv T rc S (separateBoundary hinv T rc S S.boundary.length)
    [strictTransformAtLength (separateBoundary hinv T rc S S.boundary.length) H] S.boundary.length 0

def sizeBound (T S : MarkedIdealWithBoundary.{u}) (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary) :
    Option (BlowupSequenceData T.scheme) :=
  if h : ∃ d : BlowupSequenceData T.scheme,
      IsStrictPullbackBlowupSeq φ s.toBlowupSequenceData.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux then
    some h.choose
  else
    none

def asMarkedSeq (T : MarkedIdealWithBoundary.{u}) (d : BlowupSequenceData T.scheme) : T.SequenceOfBlowups_2 :=
  if h : d.IsMarked T.objSpec T.ideal T.mult T.boundary then
    (d.toMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary h).toMarkedSequenceOfBlowups
  else
    emptyMarkedSeq T

def dropTrivialBoundary (T : MarkedIdealWithBoundary.{u}) : MarkedIdealWithBoundary.{u} :=
  T.withBoundary (T.boundary.filter (fun D => decide (D ≠ ⊤)))

theorem dropTrivialBoundary_def (T : MarkedIdealWithBoundary.{u}) :
    dropTrivialBoundary T = T.withBoundary (T.boundary.filter (fun D => decide (D ≠ ⊤))) := rfl

@[simp] theorem dropTrivialBoundary_baseField (T : MarkedIdealWithBoundary.{u}) : (dropTrivialBoundary T).base = T.base := rfl

@[simp] theorem dropTrivialBoundary_scheme (T : MarkedIdealWithBoundary.{u}) : (dropTrivialBoundary T).scheme = T.scheme := rfl

@[simp] theorem dropTrivialBoundary_structureMorphism (T : MarkedIdealWithBoundary.{u}) : (dropTrivialBoundary T).objSpec = T.objSpec := rfl

@[simp] theorem dropTrivialBoundary_ideal (T : MarkedIdealWithBoundary.{u}) : (dropTrivialBoundary T).ideal = T.ideal := rfl

@[simp] theorem dropTrivialBoundary_mult (T : MarkedIdealWithBoundary.{u}) : (dropTrivialBoundary T).mult = T.mult := rfl

@[simp] theorem dropTrivialBoundary_dim (T : MarkedIdealWithBoundary.{u}) : (dropTrivialBoundary T).dim = T.dim := rfl

theorem dropTrivialBoundary_boundary (T : MarkedIdealWithBoundary.{u}) :
    (dropTrivialBoundary T).boundary = T.boundary.filter (fun D => decide (D ≠ ⊤)) := rfl

def reduceOrderOfValid (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (hvImpl : T.IsAdmissibleImpl) : T.SequenceOfBlowups_2 :=
  have hft : LocallyOfFiniteType (dropTrivialBoundary T).objSpec := hvImpl.locallyOfFiniteType
  let W := tunedIdeal (dropTrivialBoundary T) hft
  let μ := tuningExponent (dropTrivialBoundary T).mult
  let D := maxContactCover (dropTrivialBoundary T) hft W μ
  let S := D.lowerTriple W μ
  match sizeBound (dropTrivialBoundary T) S D.disjointUnionMap (reduceAlongHypersurface hinv (dropTrivialBoundary T) rc S D.iInfImageIdeal) with
  | some d => asMarkedSeq T d
  | none => emptyMarkedSeq T

def reduceOrder (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) : T.SequenceOfBlowups_2 :=
  if hvImpl : T.IsAdmissibleImpl then
    if orderAtLeastLocus T.ideal T.mult = ∅ then emptyMarkedSeq T else reduceOrderOfValid hinv T rc hvImpl
  else
    emptyMarkedSeq T

theorem reduceOrder_of_orderAtLeastLocus_eq_empty (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (hvImpl : T.IsAdmissibleImpl)
    (h : orderAtLeastLocus T.ideal T.mult = ∅) : reduceOrder hinv T rc = emptyMarkedSeq T := by
  unfold reduceOrder
  rw [dif_pos hvImpl, if_pos h]

def markedIdealWithBoundaryDim (hinv : ComapIsoInvariance.{u}) :
    ∀ T : MarkedIdealWithBoundary.{u}, (∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) → T.SequenceOfBlowups_2 :=
  fun T rc => reduceOrder hinv T rc

end MaxContactReduction

end FunctorialResolution

end
