import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceIsomorphism
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionBaseChange
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.SequenceOfBlowupsPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.BlowupDataOfSequence
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubmodule
import R.ResolutionOfSingularities.OrderReduction.TunedMarkedBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.LowerDimReductionSmoothPullback
import R.ResolutionOfSingularities.OrderReduction.BlowupSeqComparison
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.IteratedStrictTransformPullback
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.SameNontrivialBoundary
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionNonincreasing
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace RootMaxContactCoverProperties

private theorem take_append_getElem_cons_drop {α : Type v} (L : List α) (i : ℕ)
    (h : i < L.length) : L.take i ++ L[i] :: L.drop (i + 1) = L := by
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

private theorem markedIdealWithBoundarySame {X : Scheme.{u}} (L₁ L₂ L₂' : List X.IdealSheafData)
    (h : L₂ = L₂') (hbe : MarkedIdealWithBoundary.SameNontrivialBoundary L₁ L₂') :
    MarkedIdealWithBoundary.SameNontrivialBoundary L₁ L₂ := by
  subst h
  exact hbe

private theorem sameNontrivialBoundary_congr_2 {X : Scheme.{u}} (L₁ L₁' L₂ L₂' : List X.IdealSheafData)
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hbe : MarkedIdealWithBoundary.SameNontrivialBoundary L₁' L₂') :
    MarkedIdealWithBoundary.SameNontrivialBoundary L₁ L₂ := by
  subst h₁
  subst h₂
  exact hbe

private theorem isPullback_congr_2 {X₀ Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) (sbase : SequenceOfBlowups X₀)
    {t₁ t₂ : SequenceOfBlowups Y₀} (h : t₁ = t₂) (hp : IsPullbackBlowupSequence φ t₁ sbase) :
    IsPullbackBlowupSequence φ t₂ sbase := by
  subst h
  exact hp

private theorem isPullbackBlowupSequence (F : PrincipalizationAssignment.{u}) {X₀ : Scheme.{u}}
    (sbase : SequenceOfBlowups X₀) {T₁ T₂ : MarkedIdealWithBoundary.{u}} (h : T₁ = T₂)
    (φ₁ : T₁.scheme ⟶ X₀) (φ₂ : T₂.scheme ⟶ X₀) (hφ : HEq φ₁ φ₂)
    (hp : IsPullbackBlowupSequence φ₁ (F T₁).toSequenceOfBlowups sbase) :
    IsPullbackBlowupSequence φ₂ (F T₂).toSequenceOfBlowups sbase := by
  subst h
  have hee : φ₁ = φ₂ := eq_of_heq hφ
  subst hee
  exact hp

private theorem isAdmissible_of_eq_2 {T₁ T₂ : MarkedIdealWithBoundary.{u}} (h : T₁ = T₂) (hvImpl : T₂.IsAdmissibleImpl) :
    T₁.IsAdmissibleImpl := by
  subst h
  exact hvImpl

private theorem pred_dim_of_eq_2 {T₁ T₂ : MarkedIdealWithBoundary.{u}} (h : T₁ = T₂) (P : ℕ → Prop)
    (hp : P T₂.dim) : P T₁.dim := by
  subst h
  exact hp

private theorem isOrderBoundedByMult_of_eq {T₁ T₂ : MarkedIdealWithBoundary.{u}} (h : T₁ = T₂)
    (ho : T₂.IsOrderBoundedByMult) : T₁.IsOrderBoundedByMult := by
  subst h
  exact ho

private theorem locallyOfFiniteType_of_eq {T₁ T₂ : MarkedIdealWithBoundary.{u}} (h : T₁ = T₂)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.objSpec) :
    AlgebraicGeometry.LocallyOfFiniteType T₁.objSpec := by
  subst h
  exact h₂

private theorem isBalanced_of_eq_2 {T₁ T₂ : MarkedIdealWithBoundary.{u}} (h : T₁ = T₂)
    (h₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.objSpec)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.objSpec)
    (hd : T₂.IsBalancedImpl h₂) : T₁.IsBalancedImpl h₁ := by
  subst h
  exact hd

private theorem isPullback_of_sameNontrivialBoundary
    (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u}) (j c : ℕ)
    (hshift : IsBoundaryPositionInvariant P A)
    (W : MarkedIdealWithBoundary.{u}) (hWP : P W.dim) (hWO : W.IsOrderBoundedByMult)
    (hftW : AlgebraicGeometry.LocallyOfFiniteType W.objSpec) (hWD : W.IsBalancedImpl hftW)
    (E₁ E₂ E₁' E₂' : List W.scheme.IdealSheafData) (Dv : W.scheme.IdealSheafData)
    (markedIdealWithBoundarySame_9 : MarkedIdealWithBoundary.SameNontrivialBoundary E₁ E₁')
    (markedIdealWithBoundarySame_8 : MarkedIdealWithBoundary.SameNontrivialBoundary E₂ E₂')
    (hlen : E₁.length = j) (hlen' : E₁'.length = c)
    (hV1 : (W.withBoundary (E₁ ++ Dv :: E₂)).IsAdmissibleImpl)
    (hV2 : (W.withBoundary (E₁' ++ Dv :: E₂')).IsAdmissibleImpl)
    {X₀ : Scheme.{u}} (φ : (W.withBoundary (E₁ ++ Dv :: E₂)).scheme ⟶ X₀)
    (sbase : SequenceOfBlowups X₀)
    (hpullImpl : IsPullbackBlowupSequence φ (A j (W.withBoundary (E₁ ++ Dv :: E₂))).toSequenceOfBlowups sbase) :
    IsPullbackBlowupSequence φ (A c (W.withBoundary (E₁' ++ Dv :: E₂'))).toSequenceOfBlowups sbase := by
  have hEqImpl := hshift.shift W hWP hWO hftW hWD E₁ E₂ E₁' E₂' Dv markedIdealWithBoundarySame_9 markedIdealWithBoundarySame_8 hV1 hV2
  rw [hlen, hlen'] at hEqImpl
  exact IsPullbackBlowupSequence.of_isomorphic hpullImpl hEqImpl

private theorem isPullbackBlowupSequence_pullbackAlong
    (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u}) (Bl : PrincipalizationAssignment.{u}) (j c : ℕ)
    (hspec : IsBoundaryDivisorReduction P j (A j) Bl) (hshift : IsBoundaryPositionInvariant P A)
    (V : MarkedIdealWithBoundary.{u}) (hVv : V.IsAdmissibleImpl) (hP : P V.dim) (hO : V.IsOrderBoundedByMult)
    (hftV : AlgebraicGeometry.LocallyOfFiniteType V.objSpec) (hDb : V.IsBalancedImpl hftV)
    (Y : Scheme.{u}) (qy : Y ⟶ Spec (CommRingCat.of V.base)) (hmapImpl : Y ⟶ V.scheme)
    (hsmImpl : AlgebraicGeometry.Smooth hmapImpl) (hqyImpl : hmapImpl ≫ V.objSpec = qy)
    (LT : List Y.IdealSheafData)
    (hVv' : ((V.pullbackAlong Y qy hmapImpl).withBoundary LT).IsAdmissibleImpl)
    (hP' : P ((V.pullbackAlong Y qy hmapImpl).withBoundary LT).dim)
    (hO' : ((V.pullbackAlong Y qy hmapImpl).withBoundary LT).IsOrderBoundedByMult)
    (hftV' : AlgebraicGeometry.LocallyOfFiniteType
      ((V.pullbackAlong Y qy hmapImpl).withBoundary LT).objSpec)
    (hDb' : ((V.pullbackAlong Y qy hmapImpl).withBoundary LT).IsBalancedImpl hftV')
    (CanonicalHeightsImpl : List V.scheme.IdealSheafData) (hBoundaryEqCanonicalHeights : V.boundary = CanonicalHeightsImpl)
    (hjLbd : j < CanonicalHeightsImpl.length) (hcLT : c < LT.length)
    (hgetImpl : (CanonicalHeightsImpl[j]'hjLbd).comap hmapImpl = LT[c]'hcLT)
    (hfull : MarkedIdealWithBoundary.SameNontrivialBoundary (CanonicalHeightsImpl.map (fun D => D.comap hmapImpl)) LT)
    (hpre : MarkedIdealWithBoundary.SameNontrivialBoundary ((CanonicalHeightsImpl.take j).map (fun D => D.comap hmapImpl)) (LT.take c))
    (hsuf : MarkedIdealWithBoundary.SameNontrivialBoundary ((CanonicalHeightsImpl.drop (j + 1)).map (fun D => D.comap hmapImpl))
      (LT.drop (c + 1))) :
    IsPullbackBlowupSequence hmapImpl (A c ((V.pullbackAlong Y qy hmapImpl).withBoundary LT)).toSequenceOfBlowups
      (A j V).toSequenceOfBlowups := by
  have := hsmImpl
  have hPBb : (V.pullbackAlong Y qy hmapImpl).boundary = CanonicalHeightsImpl.map (fun D => D.comap hmapImpl) :=
    (MarkedIdealWithBoundary.pullbackAlong_boundary V Y qy hmapImpl).trans
      (congrArg (List.map (fun D => D.comap hmapImpl)) hBoundaryEqCanonicalHeights)
  have hjVImpl : j < V.boundary.length := by
    rw [hBoundaryEqCanonicalHeights]
    exact hjLbd
  have hmaplen : (CanonicalHeightsImpl.map (fun D => D.comap hmapImpl)).length = CanonicalHeightsImpl.length := by simp
  have hlenPB : (V.pullbackAlong Y qy hmapImpl).boundary.length = CanonicalHeightsImpl.length := by
    rw [hPBb]
    exact hmaplen
  have hjPB : j < (V.pullbackAlong Y qy hmapImpl).boundary.length := by
    rw [hlenPB]
    exact hjLbd
  have hPW : P (V.pullbackAlong Y qy hmapImpl).dim := hP'
  have hOW : (V.pullbackAlong Y qy hmapImpl).IsOrderBoundedByMult := hO'
  have hftW : AlgebraicGeometry.LocallyOfFiniteType (V.pullbackAlong Y qy hmapImpl).objSpec := hftV'
  have hDW : (V.pullbackAlong Y qy hmapImpl).IsBalancedImpl hftW := hDb'
  have hLTbe : MarkedIdealWithBoundary.SameNontrivialBoundary LT (V.pullbackAlong Y qy hmapImpl).boundary :=
    markedIdealWithBoundarySame LT (V.pullbackAlong Y qy hmapImpl).boundary
      (CanonicalHeightsImpl.map (fun D => D.comap hmapImpl)) hPBb hfull.symm
  have hPBV : (V.pullbackAlong Y qy hmapImpl).IsAdmissibleImpl :=
    MarkedIdealWithBoundary.validOfSameNontrivialBoundary ((V.pullbackAlong Y qy hmapImpl).withBoundary LT)
      (V.pullbackAlong Y qy hmapImpl).boundary hVv' hLTbe
  have hsplitImpl : (CanonicalHeightsImpl.take j).map (fun D => D.comap hmapImpl) ++ (LT[c]'hcLT)
        :: (CanonicalHeightsImpl.drop (j + 1)).map (fun D => D.comap hmapImpl) = CanonicalHeightsImpl.map (fun D => D.comap hmapImpl) := by
    rw [← hgetImpl]
    have h := congrArg (fun L : List V.scheme.IdealSheafData => L.map (fun D => D.comap hmapImpl))
      (take_append_getElem_cons_drop CanonicalHeightsImpl j hjLbd)
    simpa only [List.map_append, List.map_cons] using h
  have hsplitLT : LT.take c ++ (LT[c]'hcLT) :: LT.drop (c + 1) = LT :=
    take_append_getElem_cons_drop LT c hcLT
  have hPBself : (V.pullbackAlong Y qy hmapImpl).withBoundary
        ((CanonicalHeightsImpl.take j).map (fun D => D.comap hmapImpl) ++ (LT[c]'hcLT)
          :: (CanonicalHeightsImpl.drop (j + 1)).map (fun D => D.comap hmapImpl)) = V.pullbackAlong Y qy hmapImpl :=
    (congrArg (MarkedIdealWithBoundary.withBoundary (V.pullbackAlong Y qy hmapImpl))
      (hsplitImpl.trans hPBb.symm)).trans (MarkedIdealWithBoundary.withBoundary_self _)
  have hPBeq : (V.pullbackAlong Y qy hmapImpl).withBoundary
        (LT.take c ++ (LT[c]'hcLT) :: LT.drop (c + 1))
      = (V.pullbackAlong Y qy hmapImpl).withBoundary LT :=
    congrArg (MarkedIdealWithBoundary.withBoundary (V.pullbackAlong Y qy hmapImpl)) hsplitLT
  have hpullPB := hspec.isPullbackBlowupSequence_of_smooth V hVv hP hO hDb hjVImpl Y qy hmapImpl hqyImpl hPBV hPW hOW hDW hjPB
  have hpull1 : IsPullbackBlowupSequence hmapImpl
      (A j ((V.pullbackAlong Y qy hmapImpl).withBoundary
        ((CanonicalHeightsImpl.take j).map (fun D => D.comap hmapImpl) ++ (LT[c]'hcLT)
          :: (CanonicalHeightsImpl.drop (j + 1)).map (fun D => D.comap hmapImpl)))).toSequenceOfBlowups
      (A j V).toSequenceOfBlowups :=
    isPullback_congr_2 hmapImpl (A j V).toSequenceOfBlowups
      (eq_of_heq ((A j).toSequenceOfBlowups_heq_of_eq hPBself.symm)) hpullPB
  have hV1 : ((V.pullbackAlong Y qy hmapImpl).withBoundary
      ((CanonicalHeightsImpl.take j).map (fun D => D.comap hmapImpl) ++ (LT[c]'hcLT)
        :: (CanonicalHeightsImpl.drop (j + 1)).map (fun D => D.comap hmapImpl))).IsAdmissibleImpl := by
    rw [hPBself]
    exact hPBV
  have hV2 : ((V.pullbackAlong Y qy hmapImpl).withBoundary
      (LT.take c ++ (LT[c]'hcLT) :: LT.drop (c + 1))).IsAdmissibleImpl := by
    rw [hPBeq]
    exact hVv'
  have hlenE1 : ((CanonicalHeightsImpl.take j).map (fun D => D.comap hmapImpl)).length = j := by
    simp only [List.length_map, List.length_take]
    omega
  have hlenE1' : (LT.take c).length = c := by
    simp only [List.length_take]
    omega
  have hres := isPullback_of_sameNontrivialBoundary P A j c hshift (V.pullbackAlong Y qy hmapImpl) hPW hOW hftW hDW
    ((CanonicalHeightsImpl.take j).map (fun D => D.comap hmapImpl)) ((CanonicalHeightsImpl.drop (j + 1)).map (fun D => D.comap hmapImpl))
    (LT.take c) (LT.drop (c + 1)) (LT[c]'hcLT) hpre hsuf hlenE1 hlenE1' hV1 hV2 hmapImpl
    (A j V).toSequenceOfBlowups hpull1
  exact isPullback_congr_2 hmapImpl (A j V).toSequenceOfBlowups
    (eq_of_heq ((A c).toSequenceOfBlowups_heq_of_eq hPBeq)) hres

variable (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u}) (Bl : PrincipalizationAssignment.{u}) (j : ℕ)
  (S : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
  (s' : MarkedBlowupSequenceData (NontrivialBoundary.pullbackWithNontrivialBoundary S q).objSpec (NontrivialBoundary.pullbackWithNontrivialBoundary S q).ideal
      (NontrivialBoundary.pullbackWithNontrivialBoundary S q).mult (NontrivialBoundary.pullbackWithNontrivialBoundary S q).boundary)
  (Dt : SequenceOfBlowupsPullback q s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
  (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
  (hftT : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (NontrivialBoundary.pullbackWithNontrivialBoundary S q).objSpec))

theorem isPullbackBlowupSequence_derivedTriple
    (hstar : MaxContactCoverProperties.{u})
    (hspec : IsBoundaryDivisorReduction P j (A j) Bl)
    (hshift : IsBoundaryPositionInvariant P A)
    (hV : S.IsAdmissibleImpl) (hV' : (NontrivialBoundary.pullbackWithNontrivialBoundary S q).IsAdmissibleImpl)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hO' : ∀ x : ↥(NontrivialBoundary.pullbackWithNontrivialBoundary S q).scheme,
      orderAt (NontrivialBoundary.pullbackWithNontrivialBoundary S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hlive : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hPU : P (MaxContactCoverData.derivedTriple S s hftS [] 0).dim)
    (hVU : (MaxContactCoverData.derivedTriple S s hftS [] 0).IsAdmissibleImpl)
    (hPU' : P (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0).dim)
    (hVU' : (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0).IsAdmissibleImpl) :
    IsPullbackBlowupSequence Dt.lastMap
      (A (NontrivialBoundary.survivingBoundaryCount S q j)
        (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0)).toSequenceOfBlowups
      (A j (MaxContactCoverData.derivedTriple S s hftS [] 0)).toSequenceOfBlowups := by
  classical
  have hflatq : AlgebraicGeometry.Flat q := inferInstance
  have hSmoothLast_3 : AlgebraicGeometry.Smooth Dt.lastMap := Dt.smooth_lastMap
  have hsmImpl : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.objSpec) := by
    have hsmU := hVU.smooth
    rwa [LowerDimReductionPullback.structureMorphism_derivedTriple] at hsmU
  have hpb0 := NontrivialBoundary.pullbackAlong_derivedTriple_eq S q s s' Dt hstar hV hV' hftS hftT hsmImpl [] 0 0
  have hOU := LowerDimReductionPullback.isOrderBoundedByMult_derivedTriple hstar S hV hm hO s hftS [] 0 hVU
  have hDU := LowerDimReductionPullback.isBalanced_derivedTriple hstar S hV hm hO s hftS [] 0 hVU
  have hOU' := LowerDimReductionPullback.isOrderBoundedByMult_derivedTriple hstar (NontrivialBoundary.pullbackWithNontrivialBoundary S q) hV' hm hO' s'
    hftT [] 0 hVU'
  have hDU' := LowerDimReductionPullback.isBalanced_derivedTriple hstar (NontrivialBoundary.pullbackWithNontrivialBoundary S q) hV' hm hO' s'
    hftT [] 0 hVU'
  have hUbImpl : (MaxContactCoverData.derivedTriple S s hftS [] 0).boundary = s.boundary s.length := by
    simp
  have hjL : j < (s.boundary s.length).length :=
    lt_of_lt_of_le hj (NontrivialBoundary.length_boundary_le_length_lastBoundary S s)
  have hcLT : NontrivialBoundary.survivingBoundaryCount S q j < (s'.boundary s'.length).length :=
    lt_of_lt_of_le (NontrivialBoundary.survivingBoundaryCount_lt_length S q j hj hlive)
      (NontrivialBoundary.length_boundary_le_length_lastBoundary (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s')
  have hgetImpl : ((s.boundary s.length)[j]'hjL).comap Dt.lastMap
      = (s'.boundary s'.length)[NontrivialBoundary.survivingBoundaryCount S q j]'hcLT :=
    NontrivialBoundary.getElem_lastBoundary_comap_lastMap S q s s' Dt hstar hV hV' j hj hlive
  have hfull : MarkedIdealWithBoundary.SameNontrivialBoundary
      ((s.boundary s.length).map (fun D => D.comap Dt.lastMap)) (s'.boundary s'.length) :=
    ((NontrivialBoundary.ideal_and_boundary_comap_lastMap S q s s' Dt hstar hV hV').2).symm
  have hpre : MarkedIdealWithBoundary.SameNontrivialBoundary
      (((s.boundary s.length).take j).map (fun D => D.comap Dt.lastMap))
      ((s'.boundary s'.length).take (NontrivialBoundary.survivingBoundaryCount S q j)) :=
    NontrivialBoundary.sameNontrivialBoundary_lastBoundary_take S q s s' Dt hstar hV hV' j (le_of_lt hj)
  have hpre1 : MarkedIdealWithBoundary.SameNontrivialBoundary
      (((s.boundary s.length).take (j + 1)).map (fun D => D.comap Dt.lastMap))
      ((s'.boundary s'.length).take (NontrivialBoundary.survivingBoundaryCount S q j + 1)) := by
    have hh := NontrivialBoundary.sameNontrivialBoundary_lastBoundary_take S q s s' Dt hstar hV hV' (j + 1) hj
    rwa [NontrivialBoundary.survivingBoundaryCount_succ_of_ne_top S q j hj hlive] at hh
  have hmapsplit : ((s.boundary s.length).take (j + 1)).map (fun D => D.comap Dt.lastMap)
        ++ ((s.boundary s.length).drop (j + 1)).map (fun D => D.comap Dt.lastMap)
      = (s.boundary s.length).map (fun D => D.comap Dt.lastMap) := by
    rw [← List.map_append, List.take_append_drop]
  have hltsplit : (s'.boundary s'.length).take (NontrivialBoundary.survivingBoundaryCount S q j + 1)
        ++ (s'.boundary s'.length).drop (NontrivialBoundary.survivingBoundaryCount S q j + 1)
      = s'.boundary s'.length := List.take_append_drop _ _
  have happ := sameNontrivialBoundary_congr_2 _ _ _ _ hmapsplit hltsplit hfull
  have hsuf := NontrivialBoundary.sameNontrivialBoundary_cancel_left happ hpre1
  have hVWImpl := isAdmissible_of_eq_2 hpb0 hVU'
  have hPW' := pred_dim_of_eq_2 hpb0 P hPU'
  have hOW' := isOrderBoundedByMult_of_eq hpb0 hOU'
  have hftW' := locallyOfFiniteType_of_eq hpb0 hVU'.locallyOfFiniteType
  have hDW' := isBalanced_of_eq_2 hpb0 hftW' hVU'.locallyOfFiniteType hDU'
  have hinner := isPullbackBlowupSequence_pullbackAlong P A Bl j (NontrivialBoundary.survivingBoundaryCount S q j) hspec hshift
    (MaxContactCoverData.derivedTriple S s hftS [] 0) hVU hPU hOU hVU.locallyOfFiniteType hDU
    (s'.obj s'.length) (Dt.lastMap ≫ (MaxContactCoverData.derivedTriple S s hftS [] 0).objSpec)
    Dt.lastMap hSmoothLast_3 rfl (s'.boundary s'.length)
    hVWImpl hPW' hOW' hftW' hDW'
    (s.boundary s.length) hUbImpl hjL hcLT hgetImpl hfull hpre hsuf
  exact isPullbackBlowupSequence (A (NontrivialBoundary.survivingBoundaryCount S q j))
    (A j (MaxContactCoverData.derivedTriple S s hftS [] 0)).toSequenceOfBlowups hpb0 Dt.lastMap Dt.lastMap
    HEq.rfl hinner

include Dt in
theorem isPullbackBlowupSequence_appendLowerDimReduction_2
    (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (hstar : MaxContactCoverProperties.{u})
    (hspec : IsBoundaryDivisorReduction P j (A j) Bl)
    (hspec' : IsBoundaryDivisorReduction P (NontrivialBoundary.survivingBoundaryCount S q j)
      (A (NontrivialBoundary.survivingBoundaryCount S q j)) Bl)
    (hshift : IsBoundaryPositionInvariant P A)
    (hV : S.IsAdmissibleImpl) (hV' : (NontrivialBoundary.pullbackWithNontrivialBoundary S q).IsAdmissibleImpl)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hO' : ∀ x : ↥(NontrivialBoundary.pullbackWithNontrivialBoundary S q).scheme,
      orderAt (NontrivialBoundary.pullbackWithNontrivialBoundary S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hlive : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hPU : P (MaxContactCoverData.derivedTriple S s hftS [] 0).dim)
    (hVU : (MaxContactCoverData.derivedTriple S s hftS [] 0).IsAdmissibleImpl)
    (hPU' : P (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0).dim)
    (hVU' : (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0).IsAdmissibleImpl)
    (hdimU : (MaxContactCoverData.derivedTriple S s hftS [] 0).dim ≤ T.dim)
    (hdimU' : (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0).dim ≤ T.dim) :
    IsPullbackBlowupSequence q
      (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S₀ _ i => A i S₀) (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s'
        [] 0 (NontrivialBoundary.survivingBoundaryCount S q j)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S₀ _ i => A i S₀) S s [] 0
        j).toMarkedSequenceOfBlowups.toSequenceOfBlowups := by
  classical
  have hjb : j < ((([] : List (s.obj s.length).IdealSheafData))
      ++ List.drop 0 (s.boundary s.length)).length := by
    simpa using lt_of_lt_of_le hj (NontrivialBoundary.length_boundary_le_length_lastBoundary S s)
  have hjb' : NontrivialBoundary.survivingBoundaryCount S q j <
      ((([] : List (s'.obj s'.length).IdealSheafData))
        ++ List.drop 0 (s'.boundary s'.length)).length := by
    simpa using lt_of_lt_of_le (NontrivialBoundary.survivingBoundaryCount_lt_length S q j hj hlive)
      (NontrivialBoundary.length_boundary_le_length_lastBoundary (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s')
  obtain ⟨hmkImpl, hEqImpl, -⟩ := LowerDimReductionPullback.appendLowerDimReduction_eq_append hstar hinv T P A Bl j hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s [] 0 hftS hdimU hPU hVU hjb (by simp)
  obtain ⟨hmk', hEq', -⟩ := LowerDimReductionPullback.appendLowerDimReduction_eq_append hstar hinv T P A Bl
    (NontrivialBoundary.survivingBoundaryCount S q j) hspec' (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl)
    (NontrivialBoundary.pullbackWithNontrivialBoundary S q) hV' hm hO' s' [] 0 hftT hdimU' hPU' hVU' hjb' (by simp)
  rw [hEqImpl, hEq']
  refine isPullbackBlowupSequence_append_same_field q s _ s' _ hinv Dt ?_
  exact SequenceOfBlowupsPullback.toDataImpl
    (IsPullbackBlowupSequence.nonempty_sequenceOfBlowupsPullback
      (isPullbackBlowupSequence_derivedTriple (P := P) (A := A) (Bl := Bl) (j := j) (S := S) (q := q)
        (s := s) (s' := s') (Dt := Dt) (hftS := hftS) (hftT := hftT) (hstar := hstar)
        (hspec := hspec) (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO)
        (hO' := hO') (hj := hj) (hlive := hlive) (hPU := hPU) (hVU := hVU) (hPU' := hPU')
        (hVU' := hVU'))).some

include Dt in
def continuationComparison
    (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (hstar : MaxContactCoverProperties.{u})
    (hspec : IsBoundaryDivisorReduction P j (A j) Bl)
    (hspec' : IsBoundaryDivisorReduction P (NontrivialBoundary.survivingBoundaryCount S q j)
      (A (NontrivialBoundary.survivingBoundaryCount S q j)) Bl)
    (hshift : IsBoundaryPositionInvariant P A)
    (hV : S.IsAdmissibleImpl) (hV' : (NontrivialBoundary.pullbackWithNontrivialBoundary S q).IsAdmissibleImpl)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hO' : ∀ x : ↥(NontrivialBoundary.pullbackWithNontrivialBoundary S q).scheme,
      orderAt (NontrivialBoundary.pullbackWithNontrivialBoundary S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hlive : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hPU : P (MaxContactCoverData.derivedTriple S s hftS [] 0).dim)
    (hVU : (MaxContactCoverData.derivedTriple S s hftS [] 0).IsAdmissibleImpl)
    (hPU' : P (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0).dim)
    (hVU' : (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0).IsAdmissibleImpl)
    (hdimU : (MaxContactCoverData.derivedTriple S s hftS [] 0).dim ≤ T.dim)
    (hdimU' : (MaxContactCoverData.derivedTriple (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s' hftT [] 0).dim ≤ T.dim) :
    SequenceOfBlowupsPullback q
      (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S₀ _ i => A i S₀) (NontrivialBoundary.pullbackWithNontrivialBoundary S q) s'
        [] 0 (NontrivialBoundary.survivingBoundaryCount S q j)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      (MaxContactReduction.markedBlowupSequenceDataObjSpec hinv T (fun S₀ _ i => A i S₀) S s [] 0 j).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
  (IsPullbackBlowupSequence.nonempty_sequenceOfBlowupsPullback
    (isPullbackBlowupSequence_appendLowerDimReduction_2 (P := P) (A := A) (Bl := Bl) (j := j) (S := S) (q := q)
      (s := s) (s' := s') (Dt := Dt) (hftS := hftS) (hftT := hftT)
      (hinv := hinv) (T := T) (hstar := hstar) (hspec := hspec) (hspec' := hspec')
      (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hO' := hO')
      (hj := hj) (hlive := hlive) (hPU := hPU) (hVU := hVU) (hPU' := hPU') (hVU' := hVU')
      (hdimU := hdimU) (hdimU' := hdimU'))).some

end RootMaxContactCoverProperties

end FunctorialResolution

end
