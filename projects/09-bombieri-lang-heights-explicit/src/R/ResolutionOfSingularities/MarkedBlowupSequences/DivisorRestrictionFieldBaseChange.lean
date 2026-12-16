import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemoval
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.FieldBaseChangeCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorFamilyCenters
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothBaseChangeOnDivisor
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryData
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

namespace DivisorReduction

def StrictPullbackFieldBaseChangeOfDimLT (n : ℕ) (L : PrincipalizationAssignment.{u}) : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → T.dim < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E' →
      ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl →
      ((T.baseChangeImpl K f).withBoundary E').dim < n →
      IsStrictPullbackBlowupSeq (fieldBaseChangeProjection T K f)
        (L ((T.baseChangeImpl K f).withBoundary E')).toSequenceOfBlowups (L T).toSequenceOfBlowups

def StrictPullbackSmoothSurjectiveOfDimLT (n : ℕ) (L : PrincipalizationAssignment.{u}) : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.objSpec = q →
      ∀ (E' : List Y.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
        ((T.pullbackAlong Y q h).withBoundary E').dim < n →
        IsStrictPullbackBlowupSeq h
          (L ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups (L T).toSequenceOfBlowups

theorem strictPullbackFieldBaseChangeOfDimLT_of_isMaxOrderReduction (n : ℕ) (L O : PrincipalizationAssignment.{u})
    (hL : IsMaxOrderReduction (fun d => d < n) L O) : StrictPullbackFieldBaseChangeOfDimLT n L :=
  hL.base_change_strict

theorem strictPullbackSmoothSurjectiveOfDimLT_of_isMaxOrderReduction (n : ℕ) (L O : PrincipalizationAssignment.{u})
    (hL : IsMaxOrderReduction (fun d => d < n) L O) : StrictPullbackSmoothSurjectiveOfDimLT n L :=
  hL.smooth_pullback_strict

private theorem toSequenceOfBlowups_heq_of_eq_2 (L : PrincipalizationAssignment.{u}) {A B : MarkedIdealWithBoundary.{u}} (h : A = B) :
    HEq (L A).toSequenceOfBlowups (L B).toSequenceOfBlowups := by
  cases h; rfl

structure DivisorRestrictionFieldBaseChange : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  comapNeTop_3 :
    ∀ (T : MarkedIdealWithBoundary.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (fieldBaseChangeProjection T K f) ≠ ⊤
  subschemeEqDivisorPullbackMap :
    ∀ (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
      (hjE : j < E'.length)
      (hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.baseChangeImpl K f).scheme.IdealSheafData)
      (schemeIdealSheafData_4 : List (T.baseChangeImpl K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (fieldBaseChangeProjection T K f))
      (inStrictNormalCrossingPosition_4 : MarkedIdealWithBoundary.SameNontrivialBoundary
        (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))
        (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, hjE⟩).subscheme ⟶ ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        MarkedIdealWithBoundary.SameNontrivialBoundary ((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).boundary E'' ∧
        e ≫ fieldBaseChangeProjection (restrictToBoundaryDivisor T j hj I₀ E₀) K f =
          divisorPullbackMap T j hj I₀ E₀ (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
            (E'.get ⟨j, hjE⟩) hD ∧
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
                (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)))).dim
  lowerIdealTop_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData),
      lowerIdealWithoutBlowup ((T.baseChangeImpl K f).withBoundary E') =
        (lowerIdealWithoutBlowup T).comap (fieldBaseChangeProjection T K f)
  restrictedBoundaryEmptyCenter_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary →
      j < E'.length →
      MarkedIdealWithBoundary.SameNontrivialBoundary
        (List.take (E'.length - 1)
          ((lowerBoundaryWithoutBlowup ((T.baseChangeImpl K f).withBoundary E')).eraseIdx j))
        (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
          (List.take (T.boundary.length - 1) ((lowerBoundaryWithoutBlowup T).eraseIdx j)))
  lowerIdealPre_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → T.IsOrderBoundedByMult →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E' →
        ∀ (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary →
          ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl →
          containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE =
            (containedComponentsIdeal T j hj).comap (fieldBaseChangeProjection T K f) →
          lowerIdealAfterBlowup ((T.baseChangeImpl K f).withBoundary E') j hjE =
            (lowerIdealAfterBlowup T j hj).comap (fieldBaseChangeProjection T K f)
  restrictedBoundary_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → T.IsOrderBoundedByMult →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E' →
        ∀ (hjE : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary →
          ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl →
          containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE =
            (containedComponentsIdeal T j hj).comap (fieldBaseChangeProjection T K f) →
          MarkedIdealWithBoundary.SameNontrivialBoundary
            (List.take (E'.length - 1)
              ((lowerBoundaryAfterBlowup ((T.baseChangeImpl K f).withBoundary E') j hjE).eraseIdx j))
            (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
              (List.take (T.boundary.length - 1) ((lowerBoundaryAfterBlowup T j hj).eraseIdx j)))

private theorem restrictToBoundaryDivisor_isStrictPullbackBlowupSeq_baseChange (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hflf : DivisorRestrictionFieldBaseChange.{u}) (n : ℕ) (L : PrincipalizationAssignment.{u})
    (hfe : StrictPullbackFieldBaseChangeOfDimLT n L) (hsmImpl : StrictPullbackSmoothSurjectiveOfDimLT n L) (j : ℕ)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hdim : T.dim ≤ n)
    (hj : j < T.boundary.length) (hcs : (orderAtLeastLocus T.ideal T.mult).Nonempty)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
    (hdim' : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n)
    (hjE : j < E'.length)
    (hcs' : (orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal T.mult).Nonempty)
    (hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.baseChangeImpl K f).scheme.IdealSheafData)
    (schemeIdealSheafData_4 : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (fieldBaseChangeProjection T K f))
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))
      (List.map (fun D => D.comap (fieldBaseChangeProjection T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (hvT : (restrictToBoundaryDivisor T j hj I₀ E₀).IsAdmissibleImpl)
    (hvSImpl : (restrictToBoundaryDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE I₀' schemeIdealSheafData_4).IsAdmissibleImpl) :
    IsStrictPullbackBlowupSeq
      (divisorPullbackMap T j hj I₀ E₀ (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hjE⟩) hD)
      (L (restrictToBoundaryDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE I₀' schemeIdealSheafData_4)).toSequenceOfBlowups
      (L (restrictToBoundaryDivisor T j hj I₀ E₀)).toSequenceOfBlowups := by
  obtain ⟨E'', e, hsme, hsue, ha, hb, hc, hdbe, heVImpl, hfd⟩ :=
    hflf.subschemeEqDivisorPullbackMap T j hj K f E' hjE hD I₀ E₀ I₀' schemeIdealSheafData_4 hI hE
  have hMV : (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').IsAdmissibleImpl := heVImpl hvSImpl
  have hMdImpl : (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').dim < n := by
    rw [hfd]
    exact lt_of_lt_of_le
      (hfacts.lowerTriple_dim_lt ((T.baseChangeImpl K f).withBoundary E') hV' hcs' j hjE I₀' schemeIdealSheafData_4)
      hdim'
  have hdimT : (restrictToBoundaryDivisor T j hj I₀ E₀).dim < n :=
    lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj I₀ E₀) hdim
  have h1 := hfe (restrictToBoundaryDivisor T j hj I₀ E₀) hvT hdimT K f E'' ha hMV hMdImpl
  have hsq : divisorPullbackMap T j hj I₀ E₀ (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hjE⟩) hD ≫ (T.boundary.get ⟨j, hj⟩).subschemeι
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ fieldBaseChangeProjection T K f :=
    subschemeMapOfComap_comp (fieldBaseChangeProjection T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD
  have hidImpl : (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').ideal.comap e
      = I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι := by
    have k1Impl := hflf.comap_comap _ _ _ e
      (fieldBaseChangeProjection (restrictToBoundaryDivisor T j hj I₀ E₀) K f)
      (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    have k2Impl := congrArg
      (fun (φ : (E'.get ⟨j, hjE⟩).subscheme ⟶ (restrictToBoundaryDivisor T j hj I₀ E₀).scheme) =>
        (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap φ) hb
    have k3 := hflf.comap_comap _ _ _
      (divisorPullbackMap T j hj I₀ E₀ (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hjE⟩) hD)
      (T.boundary.get ⟨j, hj⟩).subschemeι I₀
    have k4 := congrArg
      (fun (φ : (E'.get ⟨j, hjE⟩).subscheme ⟶ T.scheme) => I₀.comap φ) hsq
    have k5 := hflf.comap_comap _ _ _ (E'.get ⟨j, hjE⟩).subschemeι
      (fieldBaseChangeProjection T K f) I₀
    have k6 := congrArg
      (fun (I : (T.baseChangeImpl K f).scheme.IdealSheafData) =>
        I.comap (E'.get ⟨j, hjE⟩).subschemeι) hI
    exact k1Impl.trans (k2Impl.trans (k3.trans (k4.trans (k5.symm.trans k6.symm))))
  have htriple : ((((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)))
      = restrictToBoundaryDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE I₀' schemeIdealSheafData_4 :=
    congrArg (fun I => (T.baseChangeImpl K f).subst (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) I
        (List.map (fun (D : (T.baseChangeImpl K f).scheme.IdealSheafData) =>
            D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)))) hidImpl
  have hbe : MarkedIdealWithBoundary.SameNontrivialBoundary
      ((((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) e).boundary
      (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
        (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))) := hdbe.symm
  have hva : (((((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)))).IsAdmissibleImpl := by
    rw [htriple]; exact hvSImpl
  have hdd : (((((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)))).dim < n := by
    rw [htriple]
    exact lt_of_lt_of_le
      (hfacts.lowerTriple_dim_lt ((T.baseChangeImpl K f).withBoundary E') hV' hcs' j hjE I₀' schemeIdealSheafData_4)
      hdim'
  have h2 := @hsmImpl (((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'') hMV hMdImpl
      (E'.get ⟨j, hjE⟩).subscheme
      ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) e hsme hsue hc
      (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
        (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))) hbe hva hdd
  have h4 : IsStrictPullbackBlowupSeq
      (divisorPullbackMap T j hj I₀ E₀ (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
        (E'.get ⟨j, hjE⟩) hD)
      (L (((((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').pullbackAlong
          (E'.get ⟨j, hjE⟩).subscheme
          ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) e).withBoundary
          (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
            (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))))).toSequenceOfBlowups
      (L (restrictToBoundaryDivisor T j hj I₀ E₀)).toSequenceOfBlowups := by
    rw [← hb]
    exact h2.comp h1
  have hLe : (L (((((restrictToBoundaryDivisor T j hj I₀ E₀).baseChangeImpl K f).withBoundary E'').pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme
        ((E'.get ⟨j, hjE⟩).subschemeι ≫ (T.baseChangeImpl K f).objSpec) e).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))))).toSequenceOfBlowups
      = (L (restrictToBoundaryDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE I₀' schemeIdealSheafData_4)).toSequenceOfBlowups :=
    eq_of_heq (toSequenceOfBlowups_heq_of_eq_2 L htriple)
  exact (congrArg (fun t : SequenceOfBlowups (E'.get ⟨j, hjE⟩).subscheme =>
      IsStrictPullbackBlowupSeq
        (divisorPullbackMap T j hj I₀ E₀ (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
          (E'.get ⟨j, hjE⟩) hD) t (L (restrictToBoundaryDivisor T j hj I₀ E₀)).toSequenceOfBlowups) hLe).mp h4

theorem restrictedFieldBaseChange_of_strictPullback (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hflf : DivisorRestrictionFieldBaseChange.{u}) (n : ℕ) (L : PrincipalizationAssignment.{u})
    (hfe : StrictPullbackFieldBaseChangeOfDimLT n L) (hsmImpl : StrictPullbackSmoothSurjectiveOfDimLT n L) (j : ℕ) :
    RestrictedPrincipalizationFieldBaseChange n L j := by
  constructor
  · intro T hV hdim hO hbal hj hcs K instK instC f E' hBEImpl htake hV' hdim' hO' hDB' hjE hcs'
      hZImpl hZ'
    exact restrictToBoundaryDivisor_isStrictPullbackBlowupSeq_baseChange hres hfacts hflf n L hfe hsmImpl j T hV hdim hj hcs K f E' hV' hdim'
      hjE hcs' (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake)
      (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T)
      (lowerIdealWithoutBlowup ((T.baseChangeImpl K f).withBoundary E'))
      (lowerBoundaryWithoutBlowup ((T.baseChangeImpl K f).withBoundary E'))
      (hflf.lowerIdealTop_baseChange T K f E')
      (hflf.restrictedBoundaryEmptyCenter_baseChange T j hj K f E' hBEImpl htake hjE)
      (hfacts.valid_lowerTop T hV hO hbal j hj hZImpl)
      (hfacts.valid_lowerTop ((T.baseChangeImpl K f).withBoundary E') hV' hO' hDB' j hjE hZ')
  · intro T hV hdim hO hbal hj hcs K instK instC f E' hBEImpl htake hV' hdim' hO' hDB' hjE hcs'
      hZImpl hZ'
    have hZ2 : containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE ≠ ⊤ := by
      rw [hZ']
      exact hflf.comapNeTop_3 T K f (containedComponentsIdeal T j hj) hZImpl
    exact restrictToBoundaryDivisor_isStrictPullbackBlowupSeq_baseChange hres hfacts hflf n L hfe hsmImpl j T hV hdim hj hcs K f E' hV' hdim'
      hjE hcs' (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake)
      (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
      (lowerIdealAfterBlowup ((T.baseChangeImpl K f).withBoundary E') j hjE)
      (lowerBoundaryAfterBlowup ((T.baseChangeImpl K f).withBoundary E') j hjE)
      (hflf.lowerIdealPre_baseChange T hV hO j hj K f E' hBEImpl hjE htake hV' hZ')
      (hflf.restrictedBoundary_baseChange T hV hO j hj K f E' hBEImpl hjE htake hV' hZ')
      (hfacts.valid_lowerPre T hV hO hbal j hj hZImpl)
      (hfacts.valid_lowerPre ((T.baseChangeImpl K f).withBoundary E') hV' hO' hDB' j hjE hZ2)

theorem divisorFamily_isStrictPullbackBlowupSeq_fieldBaseChange_of_isMaxOrderReduction
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u}) (hfbcImpl : FieldBaseChangeCompatibility.{u})
    (hflf : DivisorRestrictionFieldBaseChange.{u}) (n : ℕ) (L O : PrincipalizationAssignment.{u})
    (hL : IsMaxOrderReduction (fun d => d < n) L O) (j : ℕ)
    (hshapeImpl : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      orderAtLeastLocus T.ideal T.mult ≠ ∅ → DivisorReduction.DivisorReductionSeqEqAmbient hres L j T hV hj)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hO : T.IsOrderBoundedByMult)
    (hbal : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary)
    (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
    (hdim' : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n)
    (hO' : ((T.baseChangeImpl K f).withBoundary E').IsOrderBoundedByMult)
    (hDB' : ((T.baseChangeImpl K f).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsStrictPullbackBlowupSeq (fieldBaseChangeProjection T K f)
      (((canonicalAlgorithmRules hres).divisorFamily L j ((T.baseChangeImpl K f).withBoundary E')).toSequenceOfBlowups)
      (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups) :=
  divisorFamily_isStrictPullbackBlowupSeq_fieldBaseChange hres hfacts hbc hfbcImpl n L j
    (restrictedFieldBaseChange_of_strictPullback hres hfacts hflf n L
      (strictPullbackFieldBaseChangeOfDimLT_of_isMaxOrderReduction n L O hL)
      (strictPullbackSmoothSurjectiveOfDimLT_of_isMaxOrderReduction n L O hL) j)
    hshapeImpl T hV hdim hO hbal hj K f E' hBEImpl htake hV' hdim' hO' hDB' hjE

theorem divisorFamily_isPullbackBlowupSequence_fieldBaseChange_of_isMaxOrderReduction
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u}) (hfbcImpl : FieldBaseChangeCompatibility.{u})
    (hflf : DivisorRestrictionFieldBaseChange.{u}) (n : ℕ) (L O : PrincipalizationAssignment.{u})
    (hL : IsMaxOrderReduction (fun d => d < n) L O) (j : ℕ)
    (hshapeImpl : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      orderAtLeastLocus T.ideal T.mult ≠ ∅ → DivisorReduction.DivisorReductionSeqEqAmbient hres L j T hV hj)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hO : T.IsOrderBoundedByMult)
    (hbal : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary)
    (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
    (hdim' : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n)
    (hO' : ((T.baseChangeImpl K f).withBoundary E').IsOrderBoundedByMult)
    (hDB' : ((T.baseChangeImpl K f).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsPullbackBlowupSequence (fieldBaseChangeProjection T K f)
      (((canonicalAlgorithmRules hres).divisorFamily L j ((T.baseChangeImpl K f).withBoundary E')).toSequenceOfBlowups)
      (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups) :=
  divisorFamily_isPullbackSequenceOfBlowups_fieldBaseChange hres hfacts hbc hfbcImpl n L j
    (restrictedFieldBaseChange_of_strictPullback hres hfacts hflf n L
      (strictPullbackFieldBaseChangeOfDimLT_of_isMaxOrderReduction n L O hL)
      (strictPullbackSmoothSurjectiveOfDimLT_of_isMaxOrderReduction n L O hL) j)
    hshapeImpl
    (fun S hS hdSImpl hordBound hDS hjSImpl i hi =>
      divisorFamily_canonicalAlgorithmRules_center_nonempty hres hfacts n L O hL j S hS hdSImpl hordBound hDS hjSImpl i hi)
    (fun _Y s hs => SequenceOfBlowups.withoutIsoBlowups_isomorphic_self s hs)
    T hV hdim hO hbal hj K f E' hBEImpl htake hV' hdim' hO' hDB' hjE

end DivisorReduction

end FunctorialResolution
