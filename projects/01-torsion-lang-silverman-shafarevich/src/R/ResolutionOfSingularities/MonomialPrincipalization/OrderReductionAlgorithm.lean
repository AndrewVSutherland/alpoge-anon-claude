import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialSplitting
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

noncomputable section

namespace FunctorialResolution

section Splitting

variable {X : Scheme.{u}}

def monomialSplitting (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    X.IdealSheafData × X.IdealSheafData :=
  if h : ∃ q : X.IdealSheafData × X.IdealSheafData, IsMonomialSplitting E I q.1 q.2 then
    h.choose
  else (⊤, I)

def monomialPart (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (monomialSplitting E I).1

def nonMonomialPart (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (monomialSplitting E I).2

theorem isMonomialSplitting_monomialPart_nonMonomialPart (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (h : ∃ q : X.IdealSheafData × X.IdealSheafData, IsMonomialSplitting E I q.1 q.2) :
    IsMonomialSplitting E I (monomialPart E I) (nonMonomialPart E I) := by
  unfold monomialPart nonMonomialPart monomialSplitting
  rw [dif_pos h]
  exact h.choose_spec

end Splitting

section boundaryInProof_6

variable {X : Scheme.{u}}

def maxOrder (N : X.IdealSheafData) : ℕ :=
  sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x}

def maxOrderOn (N : X.IdealSheafData) (S : Set ↥X) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x}

end boundaryInProof_6

section boundaryInProof_3

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def markedDataOfSeq (s : MarkedBlowupSequenceData p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : MarkedSequenceOfBlowups (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    Option (MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : (BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length) then
    some ((BlowupSequenceData.ofSequenceOfBlowups t.toSequenceOfBlowups).toMarkedBlowupSequenceData (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def appendIfMarked (hinv : ComapIsoInvariance.{u}) (s : MarkedBlowupSequenceData p I m E)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : MarkedSequenceOfBlowups (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    MarkedBlowupSequenceData p I m E :=
  match markedDataOfSeq s J μ t with
  | some d => s.appendImpl d hinv
  | none => s

end boundaryInProof_3

section MarkedBlowupSequenceData_2

def tripleAtLength (T : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) : MarkedIdealWithBoundary.{u} where
  base := T.base
  instField := T.instField
  scheme := s.obj s.length
  objSpec := s.proj s.length ≫ T.objSpec
  ideal := J
  mult := μ
  boundary := s.boundary s.length

def markedBlowupSequenceDataObjSpec (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → S.SequenceOfBlowups_2)
    (s : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary :=
  if h : (tripleAtLength T s J μ).dim ≤ T.dim then
    appendIfMarked hinv s J μ (rc (tripleAtLength T s J μ) h)
  else s

def nonMonomialOrderReductionIter (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → S.SequenceOfBlowups_2) :
    ℕ → MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary
  | 0 => emptyMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary
  | n + 1 =>
    if T.mult ≤
          maxOrder (nonMonomialPart ((nonMonomialOrderReductionIter hinv T rc n).boundary
            (nonMonomialOrderReductionIter hinv T rc n).length)
            ((nonMonomialOrderReductionIter hinv T rc n).ideal (nonMonomialOrderReductionIter hinv T rc n).length)) ∧
        (orderAtLeastLocus
            (nonMonomialPart ((nonMonomialOrderReductionIter hinv T rc n).boundary
              (nonMonomialOrderReductionIter hinv T rc n).length)
              ((nonMonomialOrderReductionIter hinv T rc n).ideal (nonMonomialOrderReductionIter hinv T rc n).length))
            (maxOrder (nonMonomialPart ((nonMonomialOrderReductionIter hinv T rc n).boundary
              (nonMonomialOrderReductionIter hinv T rc n).length)
              ((nonMonomialOrderReductionIter hinv T rc n).ideal
                (nonMonomialOrderReductionIter hinv T rc n).length)))).Nonempty then
      markedBlowupSequenceDataObjSpec hinv T rc (nonMonomialOrderReductionIter hinv T rc n)
        (nonMonomialPart ((nonMonomialOrderReductionIter hinv T rc n).boundary
          (nonMonomialOrderReductionIter hinv T rc n).length)
          ((nonMonomialOrderReductionIter hinv T rc n).ideal (nonMonomialOrderReductionIter hinv T rc n).length))
        (maxOrder (nonMonomialPart ((nonMonomialOrderReductionIter hinv T rc n).boundary
          (nonMonomialOrderReductionIter hinv T rc n).length)
          ((nonMonomialOrderReductionIter hinv T rc n).ideal (nonMonomialOrderReductionIter hinv T rc n).length)))
    else nonMonomialOrderReductionIter hinv T rc n

def nonMonomialOrderReduction (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → S.SequenceOfBlowups_2) :
    MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary :=
  nonMonomialOrderReductionIter hinv T rc (maxOrder (nonMonomialPart T.boundary T.ideal) + 1)

def companionIdealReductionIter (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → S.SequenceOfBlowups_2)
    (s₀ : MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary) :
    ℕ → MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary
  | 0 => s₀
  | n + 1 =>
    if 1 ≤
        maxOrderOn
          (nonMonomialPart ((companionIdealReductionIter hinv T rc s₀ n).boundary
            (companionIdealReductionIter hinv T rc s₀ n).length)
            ((companionIdealReductionIter hinv T rc s₀ n).ideal (companionIdealReductionIter hinv T rc s₀ n).length))
          (orderAtLeastLocus ((companionIdealReductionIter hinv T rc s₀ n).ideal
            (companionIdealReductionIter hinv T rc s₀ n).length) T.mult) then
      markedBlowupSequenceDataObjSpec hinv T rc (companionIdealReductionIter hinv T rc s₀ n)
        (nonMonomialPart ((companionIdealReductionIter hinv T rc s₀ n).boundary
            (companionIdealReductionIter hinv T rc s₀ n).length)
            ((companionIdealReductionIter hinv T rc s₀ n).ideal (companionIdealReductionIter hinv T rc s₀ n).length) ^ T.mult ⊔
          (companionIdealReductionIter hinv T rc s₀ n).ideal (companionIdealReductionIter hinv T rc s₀ n).length ^
            maxOrderOn
              (nonMonomialPart ((companionIdealReductionIter hinv T rc s₀ n).boundary
                (companionIdealReductionIter hinv T rc s₀ n).length)
                ((companionIdealReductionIter hinv T rc s₀ n).ideal (companionIdealReductionIter hinv T rc s₀ n).length))
              (orderAtLeastLocus ((companionIdealReductionIter hinv T rc s₀ n).ideal
                (companionIdealReductionIter hinv T rc s₀ n).length) T.mult))
        (T.mult *
          maxOrderOn
            (nonMonomialPart ((companionIdealReductionIter hinv T rc s₀ n).boundary
              (companionIdealReductionIter hinv T rc s₀ n).length)
              ((companionIdealReductionIter hinv T rc s₀ n).ideal (companionIdealReductionIter hinv T rc s₀ n).length))
            (orderAtLeastLocus ((companionIdealReductionIter hinv T rc s₀ n).ideal
              (companionIdealReductionIter hinv T rc s₀ n).length) T.mult))
    else companionIdealReductionIter hinv T rc s₀ n

def companionIdealReduction (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → S.SequenceOfBlowups_2) :
    MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary :=
  companionIdealReductionIter hinv T rc (nonMonomialOrderReduction hinv T rc)
    (maxOrderOn
      (nonMonomialPart ((nonMonomialOrderReduction hinv T rc).boundary (nonMonomialOrderReduction hinv T rc).length)
        ((nonMonomialOrderReduction hinv T rc).ideal (nonMonomialOrderReduction hinv T rc).length))
      (orderAtLeastLocus ((nonMonomialOrderReduction hinv T rc).ideal (nonMonomialOrderReduction hinv T rc).length) T.mult) + 1)

def orderReductionData (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → S.SequenceOfBlowups_2) :
    MarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary :=
  (companionIdealReduction hinv T rc).appendImpl
    (MarkedBlowupSequenceData.ofMarkedSequence
      (monomialPrincipalization hinv
        (tripleAtLength T (companionIdealReduction hinv T rc)
          ((companionIdealReduction hinv T rc).ideal (companionIdealReduction hinv T rc).length) T.mult)))
    hinv

def orderReductionSeq (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → S.SequenceOfBlowups_2) : T.SequenceOfBlowups_2 :=
  if orderAtLeastLocus T.ideal T.mult = ∅ then
    emptyMarkedSequenceOfBlowups T.objSpec T.ideal T.mult T.boundary
  else
    (orderReductionData hinv T rc).toMarkedSequenceOfBlowups

end MarkedBlowupSequenceData_2

end FunctorialResolution

end
