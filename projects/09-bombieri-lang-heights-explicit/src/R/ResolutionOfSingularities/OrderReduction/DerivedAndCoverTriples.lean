import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

namespace FunctorialResolution

namespace MaxContactCoverData

noncomputable def schemeIdealSheafData (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) : T.scheme.IdealSheafData :=
  @balancedTunedSheaf T.base _ _ T.scheme T.objSpec hvImpl.locallyOfFiniteType T.ideal T.mult

abbrev tunedMult (T : MarkedIdealWithBoundary.{u}) : ℕ := tuningExponent T.mult

noncomputable def chosenCoverData (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    MaxContactReduction.FiniteOpenCoverWithIdeals T :=
  MaxContactReduction.maxContactCover T hvImpl.locallyOfFiniteType (schemeIdealSheafData T hvImpl) (tunedMult T)

theorem isMaxContactCover_maxContactCover (T : MarkedIdealWithBoundary.{u})
    (hft : LocallyOfFiniteType T.objSpec) (W : T.scheme.IdealSheafData) (μ : ℕ)
    (h : ∃ D : MaxContactReduction.FiniteOpenCoverWithIdeals T, MaxContactReduction.IsMaxContactCover T D hft W μ) :
    MaxContactReduction.IsMaxContactCover T (MaxContactReduction.maxContactCover T hft W μ) hft W μ := by
  have he : MaxContactReduction.maxContactCover T hft W μ = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

theorem isMaxContactCover_chosenCoverData (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (h : ∃ D : MaxContactReduction.FiniteOpenCoverWithIdeals T,
      MaxContactReduction.IsMaxContactCover T D hvImpl.locallyOfFiniteType (schemeIdealSheafData T hvImpl) (tunedMult T)) :
    MaxContactReduction.IsMaxContactCover T (chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (schemeIdealSheafData T hvImpl) (tunedMult T) :=
  isMaxContactCover_maxContactCover T hvImpl.locallyOfFiniteType (schemeIdealSheafData T hvImpl) (tunedMult T) h

@[reducible] noncomputable def coverMapImpl (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (chosenCoverData T hvImpl).disjointUnionImpl ⟶ T.scheme :=
  (chosenCoverData T hvImpl).disjointUnionMap

theorem coverMap_eq_sigmaOpensDesc (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    coverMapImpl T hvImpl = sigmaOpensDesc T.scheme (chosenCoverData T hvImpl).opensImpl := rfl

theorem etale_coverMap_of_isAdmissible (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    Etale (coverMapImpl T hvImpl) := by
  rw [coverMap_eq_sigmaOpensDesc]
  exact etale_sigmaOpensDesc T.scheme (chosenCoverData T hvImpl).opensImpl

instance instEtaleCoverMap (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    Etale (coverMapImpl T hvImpl) :=
  etale_coverMap_of_isAdmissible T hvImpl

theorem smooth_coverMap_of_isAdmissible (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    AlgebraicGeometry.Smooth (coverMapImpl T hvImpl) := by
  have : Etale (coverMapImpl T hvImpl) := etale_coverMap_of_isAdmissible T hvImpl
  infer_instance

instance instSmoothCoverMap (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    AlgebraicGeometry.Smooth (coverMapImpl T hvImpl) :=
  smooth_coverMap_of_isAdmissible T hvImpl

theorem flat_coverMap_of_isAdmissible (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    AlgebraicGeometry.Flat (coverMapImpl T hvImpl) := by
  have : Etale (coverMapImpl T hvImpl) := etale_coverMap_of_isAdmissible T hvImpl
  infer_instance

instance instFlatCoverMap (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    AlgebraicGeometry.Flat (coverMapImpl T hvImpl) :=
  flat_coverMap_of_isAdmissible T hvImpl

theorem locallyOfFiniteType_coverMap (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    LocallyOfFiniteType (coverMapImpl T hvImpl) := by
  rw [coverMap_eq_sigmaOpensDesc]
  exact locallyOfFiniteType_sigmaOpensDesc T.scheme (chosenCoverData T hvImpl).opensImpl

instance instLocallyOfFiniteTypeCoverMap (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    LocallyOfFiniteType (coverMapImpl T hvImpl) :=
  locallyOfFiniteType_coverMap T hvImpl

theorem surjectiveCoverMap (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (h : MaxContactReduction.IsMaxContactCover T (chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (schemeIdealSheafData T hvImpl) (tunedMult T)) :
    Surjective (coverMapImpl T hvImpl) := by
  rw [coverMap_eq_sigmaOpensDesc]
  exact surjective_sigmaOpensDesc T.scheme (chosenCoverData T hvImpl).opensImpl h.covers

@[reducible] noncomputable def coverMaxContactIdeal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (chosenCoverData T hvImpl).disjointUnionImpl.IdealSheafData :=
  (chosenCoverData T hvImpl).iInfImageIdeal

noncomputable def coverTriple (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) : MarkedIdealWithBoundary.{u} :=
  (chosenCoverData T hvImpl).lowerTriple (schemeIdealSheafData T hvImpl) (tunedMult T)

@[simp] theorem coverTriple_scheme (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (coverTriple T hvImpl).scheme = (chosenCoverData T hvImpl).disjointUnionImpl := rfl

@[simp] theorem coverTriple_baseField (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (coverTriple T hvImpl).base = T.base := rfl

@[simp] theorem coverTriple_structureMorphism (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (coverTriple T hvImpl).objSpec = coverMapImpl T hvImpl ≫ T.objSpec := rfl

@[simp] theorem coverTriple_ideal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (coverTriple T hvImpl).ideal = (schemeIdealSheafData T hvImpl).comap (coverMapImpl T hvImpl) := rfl

@[simp] theorem coverTriple_mult (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (coverTriple T hvImpl).mult = tunedMult T := rfl

@[simp] theorem coverTriple_boundary (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (coverTriple T hvImpl).boundary = T.boundary.map (fun D => D.comap (coverMapImpl T hvImpl)) := rfl

@[simp] theorem coverTriple_dim (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (coverTriple T hvImpl).dim = krullDimSucc (chosenCoverData T hvImpl).disjointUnionImpl := rfl

noncomputable def coverMarkedBlowupData (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) (hinv : ComapIsoInvariance.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) :
    MarkedBlowupSequenceData (coverTriple T hvImpl).objSpec (coverTriple T hvImpl).ideal
      (coverTriple T hvImpl).mult (coverTriple T hvImpl).boundary :=
  MaxContactReduction.reduceAlongHypersurface hinv T rc (coverTriple T hvImpl) (coverMaxContactIdeal T hvImpl)

theorem cover_eq_reduceAlongHypersurface (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) (hinv : ComapIsoInvariance.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) :
    coverMarkedBlowupData T hvImpl hinv rc =
      MaxContactReduction.reduceAlongHypersurface hinv T rc (coverTriple T hvImpl) (coverMaxContactIdeal T hvImpl) := rfl

theorem isStrictPullbackBlowupSeq_of_descendStrictPullback_eq_some {T S : MarkedIdealWithBoundary.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary) {d : BlowupSequenceData T.scheme}
    (hd : MaxContactReduction.sizeBound T S φ s = some d) :
    IsStrictPullbackBlowupSeq φ s.toBlowupSequenceData.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux := by
  by_cases hex : ∃ e : BlowupSequenceData T.scheme, IsStrictPullbackBlowupSeq φ s.toBlowupSequenceData.toSequenceOfBlowupsAux e.toSequenceOfBlowupsAux
  · have he : MaxContactReduction.sizeBound T S φ s = some hex.choose := dif_pos hex
    rw [he] at hd
    have h2 : hex.choose = d := Option.some.inj hd
    exact h2 ▸ hex.choose_spec
  · have he : MaxContactReduction.sizeBound T S φ s = none := dif_neg hex
    rw [he] at hd
    simp at hd

theorem exists_descendStrictPullback_eq_some {T S : MarkedIdealWithBoundary.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (h : ∃ d : BlowupSequenceData T.scheme, IsStrictPullbackBlowupSeq φ s.toBlowupSequenceData.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) :
    ∃ d : BlowupSequenceData T.scheme, MaxContactReduction.sizeBound T S φ s = some d :=
  ⟨h.choose, dif_pos h⟩

theorem maxContactReductionEqNone {T S : MarkedIdealWithBoundary.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (h : ¬ ∃ d : BlowupSequenceData T.scheme, IsStrictPullbackBlowupSeq φ s.toBlowupSequenceData.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) :
    MaxContactReduction.sizeBound T S φ s = none :=
  dif_neg h

theorem asMarkedSeq_eq_toMarkedSequence_of_isMarked (T : MarkedIdealWithBoundary.{u}) (d : BlowupSequenceData T.scheme)
    (h : d.IsMarked T.objSpec T.ideal T.mult T.boundary) :
    MaxContactReduction.asMarkedSeq T d =
      (d.toMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary h).toMarkedSequenceOfBlowups :=
  dif_pos h

theorem maxContactReductionIdentity_2 (T : MarkedIdealWithBoundary.{u}) (d : BlowupSequenceData T.scheme)
    (h : ¬ d.IsMarked T.objSpec T.ideal T.mult T.boundary) :
    MaxContactReduction.asMarkedSeq T d = MaxContactReduction.emptyMarkedSeq T :=
  dif_neg h

theorem asMarkedSeq_toSequenceOfBlowups (T : MarkedIdealWithBoundary.{u}) (d : BlowupSequenceData T.scheme)
    (h : d.IsMarked T.objSpec T.ideal T.mult T.boundary) :
    (MaxContactReduction.asMarkedSeq T d).toSequenceOfBlowups = d.toSequenceOfBlowupsAux := by
  rw [asMarkedSeq_eq_toMarkedSequence_of_isMarked T d h,
    BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]

theorem reduceOrder_eq_asMarkedSeq (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (hvImpl : T.IsAdmissibleImpl)
    (hNeInProof : orderAtLeastLocus T.ideal T.mult ≠ ∅)
    (htrim : (MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl) (d : BlowupSequenceData T.scheme)
    (hd : MaxContactReduction.sizeBound (MaxContactReduction.dropTrivialBoundary T)
        (coverTriple (MaxContactReduction.dropTrivialBoundary T) htrim)
        (coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrim)
        (coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrim hinv rc) = some d) :
    MaxContactReduction.reduceOrder hinv T rc = MaxContactReduction.asMarkedSeq T d := by
  have key : MaxContactReduction.reduceOrderOfValid hinv T rc hvImpl = MaxContactReduction.asMarkedSeq T d := by
    show (match MaxContactReduction.sizeBound (MaxContactReduction.dropTrivialBoundary T)
            (coverTriple (MaxContactReduction.dropTrivialBoundary T) htrim)
            (coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrim)
            (coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrim hinv rc) with
          | some e => MaxContactReduction.asMarkedSeq T e
          | none => MaxContactReduction.emptyMarkedSeq T) = MaxContactReduction.asMarkedSeq T d
    rw [hd]
  unfold MaxContactReduction.reduceOrder
  rw [dif_pos hvImpl, if_neg hNeInProof, key]

theorem reduceOrder_eq_toMarkedSequence (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (hvImpl : T.IsAdmissibleImpl)
    (hNeInProof : orderAtLeastLocus T.ideal T.mult ≠ ∅)
    (htrim : (MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl) (d : BlowupSequenceData T.scheme)
    (hd : MaxContactReduction.sizeBound (MaxContactReduction.dropTrivialBoundary T)
        (coverTriple (MaxContactReduction.dropTrivialBoundary T) htrim)
        (coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrim)
        (coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrim hinv rc) = some d)
    (hm : d.IsMarked T.objSpec T.ideal T.mult T.boundary) :
    MaxContactReduction.reduceOrder hinv T rc =
      (d.toMarkedBlowupSequenceData T.objSpec T.ideal T.mult T.boundary hm).toMarkedSequenceOfBlowups := by
  rw [reduceOrder_eq_asMarkedSeq hinv T rc hvImpl hNeInProof htrim d hd, asMarkedSeq_eq_toMarkedSequence_of_isMarked T d hm]

theorem maxContactReductionIdentity (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (hvImpl : T.IsAdmissibleImpl)
    (hNeInProof : orderAtLeastLocus T.ideal T.mult ≠ ∅)
    (htrim : (MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl)
    (hd : MaxContactReduction.sizeBound (MaxContactReduction.dropTrivialBoundary T)
        (coverTriple (MaxContactReduction.dropTrivialBoundary T) htrim)
        (coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrim)
        (coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrim hinv rc) = none) :
    MaxContactReduction.reduceOrder hinv T rc = MaxContactReduction.emptyMarkedSeq T := by
  have key : MaxContactReduction.reduceOrderOfValid hinv T rc hvImpl = MaxContactReduction.emptyMarkedSeq T := by
    show (match MaxContactReduction.sizeBound (MaxContactReduction.dropTrivialBoundary T)
            (coverTriple (MaxContactReduction.dropTrivialBoundary T) htrim)
            (coverMapImpl (MaxContactReduction.dropTrivialBoundary T) htrim)
            (coverMarkedBlowupData (MaxContactReduction.dropTrivialBoundary T) htrim hinv rc) with
          | some e => MaxContactReduction.asMarkedSeq T e
          | none => MaxContactReduction.emptyMarkedSeq T) = MaxContactReduction.emptyMarkedSeq T
    rw [hd]
  unfold MaxContactReduction.reduceOrder
  rw [dif_pos hvImpl, if_neg hNeInProof, key]

@[simp] theorem emptyMarkedSeq_length (T : MarkedIdealWithBoundary.{u}) :
    (MaxContactReduction.emptyMarkedSeq T).length = 0 :=
  emptyMarkedBlowupSequenceData_toMarkedSequence_length T.objSpec T.ideal T.mult T.boundary

section Append

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem asMarkedData_eq_some_of_isMarked (s : MarkedBlowupSequenceData p I m E) (d : BlowupSequenceData (s.obj s.length))
    (h : d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    MaxContactReduction.asMarkedData s d =
      some (d.toMarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h) :=
  dif_pos h

theorem maxContactReductionEqNone_2 (s : MarkedBlowupSequenceData p I m E) (d : BlowupSequenceData (s.obj s.length))
    (h : ¬ d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    MaxContactReduction.asMarkedData s d = none :=
  dif_neg h

theorem concatOfIsMarked_eq_append_of_isMarked (hinv : ComapIsoInvariance.{u}) (s : MarkedBlowupSequenceData p I m E)
    (d : BlowupSequenceData (s.obj s.length))
    (h : d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    MaxContactReduction.concatOfIsMarked hinv s d =
      s.appendImpl (d.toMarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m
        (s.boundary s.length) h) hinv := by
  have hr := asMarkedData_eq_some_of_isMarked s d h
  show (match MaxContactReduction.asMarkedData s d with
        | some t => s.appendImpl t hinv
        | none => s) = _
  rw [hr]

theorem maxContactReductionEqS_2 (hinv : ComapIsoInvariance.{u}) (s : MarkedBlowupSequenceData p I m E)
    (d : BlowupSequenceData (s.obj s.length))
    (h : ¬ d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    MaxContactReduction.concatOfIsMarked hinv s d = s := by
  have hr := maxContactReductionEqNone_2 s d h
  show (match MaxContactReduction.asMarkedData s d with
        | some t => s.appendImpl t hinv
        | none => s) = _
  rw [hr]

end Append

noncomputable def derivedTriple (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : MarkedIdealWithBoundary.{u} :=
  MaxContactReduction.tunedTriple S s hft extra keep

@[simp] theorem derivedTriple_scheme (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (derivedTriple S s hft extra keep).scheme = s.obj s.length := rfl

@[simp] theorem derivedTriple_mult (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (derivedTriple S s hft extra keep).mult = tuningExponent S.mult := rfl

@[simp] theorem derivedTriple_boundary (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (derivedTriple S s hft extra keep).boundary = extra ++ (s.boundary s.length).drop keep := rfl

theorem derivedTriple_structureMorphism (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (derivedTriple S s hft extra keep).objSpec = s.proj s.length ≫ S.objSpec := rfl

theorem appendLowerDimReduction_eq_concatOfIsMarked (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (nImpl : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (hdim : (derivedTriple S s hft extra keep).dim ≤ T.dim) :
    MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T rc S s extra keep nImpl =
      MaxContactReduction.concatOfIsMarked hinv s
        (BlowupSequenceData.ofSequenceOfBlowups (rc (derivedTriple S s hft extra keep) hdim nImpl).toSequenceOfBlowups) := by
  unfold MaxContactReduction.markedBlowupSequenceDataObjSpec
  rw [dif_pos hft]
  exact dif_pos hdim

theorem appendLowerDimReduction_of_not_locallyOfFiniteType (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (nImpl : ℕ)
    (hft : ¬ LocallyOfFiniteType (s.proj s.length ≫ S.objSpec)) :
    MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T rc S s extra keep nImpl = s := by
  unfold MaxContactReduction.markedBlowupSequenceDataObjSpec
  exact dif_neg hft

theorem maxContactReductionEqS (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (nImpl : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (hdim : ¬ (derivedTriple S s hft extra keep).dim ≤ T.dim) :
    MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T rc S s extra keep nImpl = s := by
  unfold MaxContactReduction.markedBlowupSequenceDataObjSpec
  rw [dif_pos hft]
  exact dif_neg hdim

@[simp] theorem separateBoundary_zero (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (S : MarkedIdealWithBoundary.{u}) :
    MaxContactReduction.separateBoundary hinv T rc S 0 =
      emptyMarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary := rfl

theorem separateBoundary_succ (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (S : MarkedIdealWithBoundary.{u}) (j : ℕ) :
    MaxContactReduction.separateBoundary hinv T rc S (j + 1) =
      MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T rc S (MaxContactReduction.separateBoundary hinv T rc S j) [] 0 j := rfl

theorem reduceAlongHypersurface_eq_appendLowerDimReduction (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.dim ≤ T.dim → ℕ → S.SequenceOfBlowups_2) (S : MarkedIdealWithBoundary.{u})
    (H : S.scheme.IdealSheafData) :
    MaxContactReduction.reduceAlongHypersurface hinv T rc S H =
      MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T rc S
        (MaxContactReduction.separateBoundary hinv T rc S S.boundary.length)
        [MaxContactReduction.strictTransformAtLength (MaxContactReduction.separateBoundary hinv T rc S S.boundary.length) H]
        S.boundary.length 0 := rfl

end MaxContactCoverData

end FunctorialResolution
