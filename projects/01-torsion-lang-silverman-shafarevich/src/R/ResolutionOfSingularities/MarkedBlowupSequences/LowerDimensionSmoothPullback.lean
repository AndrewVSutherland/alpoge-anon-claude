import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.EmptyPulledBackCenter
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothBaseChangeOnDivisor
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryData
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.SequenceOfBlowupsPullback
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

def PullbackSmoothOfDimLT (n : ℕ) (L : PrincipalizationAssignment.{u}) : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
      ∀ (E' : List Y.IdealSheafData),
        MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
        ((T.pullbackAlong Y q h).withBoundary E').dim < n →
        IsPullbackBlowupSequence h (L ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
          (L T).toSequenceOfBlowups

theorem pullbackSmoothOfDimLT_of_isMaxOrderReduction (n : ℕ) (L O : PrincipalizationAssignment.{u})
    (hL : IsMaxOrderReduction (fun d => d < n) L O) : PullbackSmoothOfDimLT n L := by
  intro T hV hdim Y q h hsmImpl hq E' hBEImpl hV' hdim'
  have := hsmImpl
  exact hL.smooth_pullback T hV hdim Y q h hq E' hBEImpl hV' hdim'

theorem isPullbackBlowupSequence_2 (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : SequenceOfBlowups X')
    (B : SequenceOfBlowups X) (hB' : B'.length = 0) (hB : B.length = 0) : IsPullbackBlowupSequence φ B' B := by
  unfold IsPullbackBlowupSequence
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.objSpec 0))).symm
    | succ k => exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi
    rw [hB'] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i k hk hik
    rw [hB'] at hk
    exact absurd hik (by omega)
  · exact hB.symm
  · intro i hi
    rw [hB] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · rintro (_ | k) hi
    · show (B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.objSpec 0))).symm).hom ≫
          Limits.pullback.fst φ (B.objSpec 0) = B'.objSpec 0
      simp [SequenceOfBlowups.projectionToBase_zero]
    · exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi _
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)

private theorem forall_ofSequenceOfBlowups_transitionMap_eq {X : Scheme.{u}} (s : SequenceOfBlowups X) :
    ∀ (j i : ℕ) (h : i ≤ j), (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl h = s.transitionMapImpl h := by
  intro j
  induction j with
  | zero =>
    intro i h
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    exact (SequenceOfBlowups.transitionMap_self _ h).trans (SequenceOfBlowups.transitionMap_self s h).symm
  | succ k ih =>
    intro i h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq
      exact (SequenceOfBlowups.transitionMap_self _ h).trans (SequenceOfBlowups.transitionMap_self s h).symm
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hb : (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl (Nat.le_succ k) = s.transitionMapImpl (Nat.le_succ k) := by
        have e1 : (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapSucc k = s.transitionMapSucc k :=
          (BlowupSequenceData.toSequenceOfBlowups_blowupMorphism (BlowupSequenceData.ofSequenceOfBlowups s) k).trans (BlowupSequenceData.ofSequenceOfBlowups_blowupMorphism s k)
        exact ((SequenceOfBlowups.blowupMorphism_eq_transitionMap _ k).symm.trans e1).trans
          (SequenceOfBlowups.blowupMorphism_eq_transitionMap s k)
      have E1Impl : (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl h
          = (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl (Nat.le_succ k) ≫
            (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl hik :=
        (SequenceOfBlowups.transitionMap_trans _ hik (Nat.le_succ k)).symm
      have E2 : s.transitionMapImpl h = s.transitionMapImpl (Nat.le_succ k) ≫ s.transitionMapImpl hik :=
        (SequenceOfBlowups.transitionMap_trans s hik (Nat.le_succ k)).symm
      have c1 := congrArg (fun g => g ≫ (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl hik) hb
      have c2 := congrArg (fun g => s.transitionMapImpl (Nat.le_succ k) ≫ g) (ih i hik)
      exact E1Impl.trans ((c1.trans c2).trans E2.symm)

private theorem ofSequenceOfBlowups_transitionMap {X : Scheme.{u}} (s : SequenceOfBlowups X) {i j : ℕ} (h : i ≤ j) :
    (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl h = s.transitionMapImpl h :=
  forall_ofSequenceOfBlowups_transitionMap_eq s j i h

private theorem ofSequenceOfBlowups_tower {X : Scheme.{u}} (s : SequenceOfBlowups X) :
    (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.towerImpl = s.towerImpl := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  have hf : (homOfLE (leOfHom f.unop)).op = f :=
    congrArg (fun g => Quiver.Hom.op g) (homOfLE_leOfHom f.unop)
  have h1 : (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.towerImpl.map f
      = (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl (leOfHom f.unop) := by
    rw [SequenceOfBlowups.transitionMap_def, hf]
  have h2 : s.towerImpl.map f = s.transitionMapImpl (leOfHom f.unop) := by
    rw [SequenceOfBlowups.transitionMap_def, hf]
  have key : (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.towerImpl.map f = s.towerImpl.map f :=
    h1.trans ((ofSequenceOfBlowups_transitionMap s (leOfHom f.unop)).trans h2.symm)
  have hidImpl : s.towerImpl.map f
      = 𝟙 (s.towerImpl.obj a) ≫ s.towerImpl.map f ≫ 𝟙 (s.towerImpl.obj b) := by
    simp
  exact key.trans hidImpl

private theorem sequenceOfBlowups_eq_of_tower_eq {X : Scheme.{u}} (s t : SequenceOfBlowups X)
    (ht : s.towerImpl = t.towerImpl) (hl : s.length = t.length)
    (hiso : HEq s.isoZero t.isoZero) (hc : HEq s.center t.center) : s = t := by
  obtain ⟨l₁, F, i₁, c₁, b₁⟩ := s
  obtain ⟨l₂, G, i₂, c₂, b₂⟩ := t
  have hl' : l₁ = l₂ := hl
  have ht' : F = G := ht
  subst hl'
  subst ht'
  have hiso' : HEq i₁ i₂ := hiso
  have hc' : HEq c₁ c₂ := hc
  obtain rfl := eq_of_heq hiso'
  obtain rfl := eq_of_heq hc'
  rfl

private theorem ofSequenceOfBlowups_toSequenceOfBlowups {X : Scheme.{u}} (s : SequenceOfBlowups X) :
    (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux = s :=
  sequenceOfBlowups_eq_of_tower_eq _ _ (ofSequenceOfBlowups_tower s) rfl (HEq.refl _) (HEq.refl _)

theorem isPullbackBlowupSequence_ofMarkedSequence (A B : MarkedIdealWithBoundary.{u})
    (φ : A.scheme ⟶ B.scheme) (sAImpl : A.SequenceOfBlowups_2) (sBImpl : B.SequenceOfBlowups_2)
    (hs : IsPullbackBlowupSequence φ sAImpl.toSequenceOfBlowups sBImpl.toSequenceOfBlowups) :
    IsPullbackBlowupSequence φ (MarkedBlowupSequenceData.ofMarkedSequence sAImpl).toBlowupSequenceData.toSequenceOfBlowupsAux
      (MarkedBlowupSequenceData.ofMarkedSequence sBImpl).toBlowupSequenceData.toSequenceOfBlowupsAux := by
  have hA : (MarkedBlowupSequenceData.ofMarkedSequence sAImpl).toBlowupSequenceData.toSequenceOfBlowupsAux = sAImpl.toSequenceOfBlowups :=
    ofSequenceOfBlowups_toSequenceOfBlowups _
  have hB : (MarkedBlowupSequenceData.ofMarkedSequence sBImpl).toBlowupSequenceData.toSequenceOfBlowupsAux = sBImpl.toSequenceOfBlowups :=
    ofSequenceOfBlowups_toSequenceOfBlowups _
  rw [hA, hB]
  exact hs

private theorem markedIdealWithBoundary_mk_ideal_congr {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ} {E : List X.IdealSheafData}
    {I₁ I₂ : X.IdealSheafData} (hI : I₁ = I₂) :
    (@MarkedIdealWithBoundary.mk k inst X p I₁ m E) = (@MarkedIdealWithBoundary.mk k inst X p I₂ m E) := by
  rw [hI]

private theorem isPullbackSequenceOfBlowups_apply_congr (L : PrincipalizationAssignment.{u})
    {X : Scheme.{u}} (B : SequenceOfBlowups X) (S S' : MarkedIdealWithBoundary.{u}) (hS : S = S')
    (φ : S.scheme ⟶ X) (φ' : S'.scheme ⟶ X) (hφ : HEq φ φ')
    (hpb : IsPullbackBlowupSequence φ (L S).toSequenceOfBlowups B) :
    IsPullbackBlowupSequence φ' (L S').toSequenceOfBlowups B := by
  subst hS
  have hee : φ = φ' := eq_of_heq hφ
  subst hee
  exact hpb

private theorem isPullbackBlowupSequence_restrictToBoundaryDivisor (n : ℕ) (L : PrincipalizationAssignment.{u})
    (hL : PullbackSmoothOfDimLT n L) (hbc : DivisorReduction.SmoothPullbackCompatibility.{u})
    (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (hsmImpl : AlgebraicGeometry.Smooth h) (hq : h ≫ T.objSpec = q)
    (E' : List Y.IdealSheafData) (hjE : j < E'.length)
    (hD : E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap h)
    (I₀' : Y.IdealSheafData) (schemeIdealSheafData_4 : List Y.IdealSheafData)
    (hI : I₀' = I₀.comap h)
    (hEqImpl : MarkedIdealWithBoundary.SameNontrivialBoundary
      (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (hadmissible : (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).IsAdmissibleImpl)
    (hdSImpl : (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).dim < n)
    (hVS' : (DivisorReduction.restrictToBoundaryDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE
      I₀' schemeIdealSheafData_4).IsAdmissibleImpl)
    (hdS' : (DivisorReduction.restrictToBoundaryDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE
      I₀' schemeIdealSheafData_4).dim < n) :
    IsPullbackBlowupSequence (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)
      (L (DivisorReduction.restrictToBoundaryDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE
        I₀' schemeIdealSheafData_4)).toSequenceOfBlowups
      (L (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀)).toSequenceOfBlowups := by
  have := hsmImpl
  have hsm0 : AlgebraicGeometry.Smooth
      (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) :=
    hbc.smooth_of_isPullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, hjE⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, hjE⟩).subschemeι h
      (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)
      ((hbc.isPullbackSubschemeMapOfComap T.scheme Y h (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, hjE⟩) hD).flip) hsmImpl
  have hic : (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι = (E'.get ⟨j, hjE⟩).subschemeι ≫ h :=
    DivisorReduction.subschemeMapOfComap_comp h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD
  have a1 : (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.objSpec)
      = ((DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.objSpec :=
    (Category.assoc _ _ _).symm
  have a2 : ((DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.objSpec
      = ((E'.get ⟨j, hjE⟩).subschemeι ≫ h) ≫ T.objSpec :=
    congrArg (fun g => g ≫ T.objSpec) hic
  have a3 : ((E'.get ⟨j, hjE⟩).subschemeι ≫ h) ≫ T.objSpec
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ (h ≫ T.objSpec) := Category.assoc _ _ _
  have a4Impl : (E'.get ⟨j, hjE⟩).subschemeι ≫ (h ≫ T.objSpec)
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ q :=
    congrArg (fun g => (E'.get ⟨j, hjE⟩).subschemeι ≫ g) hq
  have hq₀ : (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) ≫
      (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).objSpec
      = (E'.get ⟨j, hjE⟩).subschemeι ≫ q :=
    a1.trans (a2.trans (a3.trans a4Impl))
  have hIdeal : ((DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).ideal).comap
      (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)
      = I₀'.comap (E'.get ⟨j, hjE⟩).subschemeι := by
    rw [hI]
    exact DivisorReduction.comap_subschemeMapOfComap h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, hjE⟩) hD I₀
  have heq : (((DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))))
      = DivisorReduction.restrictToBoundaryDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE I₀' schemeIdealSheafData_4 :=
    markedIdealWithBoundary_mk_ideal_congr hIdeal
  have hMarkedIdealWithBoundarySame : MarkedIdealWithBoundary.SameNontrivialBoundary
      (((DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)).boundary)
      (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
        (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))) :=
    (DivisorReduction.markedIdealWithBoundaryGtComap_2 h (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, hjE⟩) hD (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j)) hEqImpl).symm
  have locInl : ((((DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))))).IsAdmissibleImpl := by
    rw [heq]; exact hVS'
  have hd₀ : ((((DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).pullbackAlong
        (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
        (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)).withBoundary
        (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
          (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))))).dim < n := by
    rw [heq]; exact hdS'
  have hmainImpl := hL (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀) hadmissible hdSImpl
    (E'.get ⟨j, hjE⟩).subscheme ((E'.get ⟨j, hjE⟩).subschemeι ≫ q)
    (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD) hq₀
    (List.map (fun D => D.comap (E'.get ⟨j, hjE⟩).subschemeι)
      (List.take (E'.length - 1) (schemeIdealSheafData_4.eraseIdx j))) hMarkedIdealWithBoundarySame locInl hd₀
  exact isPullbackSequenceOfBlowups_apply_congr L
    (L (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀)).toSequenceOfBlowups _ _ heq _ _
    (HEq.refl (DivisorReduction.divisorPullbackMap T j hj I₀ E₀ Y h (E'.get ⟨j, hjE⟩) hD)) hmainImpl

theorem restrictedSmoothPullback_of_pullbackSmoothOfDimLT
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u})
    (hdt : DivisorReduction.EmptyPulledBackCenterCompatibility.{u})
    (n : ℕ) (L : PrincipalizationAssignment.{u}) (j : ℕ) (hL : PullbackSmoothOfDimLT n L) :
    DivisorReduction.RestrictedPrincipalizationSmoothPullback n L j := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hV hdim hO hbal hj hcs Y q h hsmImpl hq E' hBEImpl htake hV' hdim' hO' hDB' hjE hcs' hZImpl hZc
      hZ'
    have := hsmImpl
    have hIc : DivisorReduction.lowerIdealWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E')
        = (DivisorReduction.lowerIdealAfterBlowup T j hj).comap h := by
      rw [DivisorReduction.lowerIdealWithoutBlowup_withBoundary T Y q h E']
      exact (hdt.lowerIdealAfterBlowupEqLowerIdeal T hV hO j hj Y h hZc).symm
    have hEcImpl : MarkedIdealWithBoundary.SameNontrivialBoundary
        (List.take (E'.length - 1)
          ((DivisorReduction.lowerBoundaryWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E')).eraseIdx j))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1)
            ((DivisorReduction.lowerBoundaryAfterBlowup T j hj).eraseIdx j))) :=
      (DivisorReduction.sameNontrivialBoundary_lowerBoundaryWithoutBlowup T j hj Y q h E' hBEImpl htake hjE).trans
        (hdt.markedIdealWithBoundaryGtComap T hV j hj Y h hZc).symm
    exact isPullbackBlowupSequence_restrictToBoundaryDivisor n L hL hbc T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
      (DivisorReduction.lowerBoundaryAfterBlowup T j hj) Y q h hsmImpl hq E' hjE
      (DivisorReduction.get_eq_comap_get_boundary T j hj Y q h E' hjE htake)
      (DivisorReduction.lowerIdealWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E'))
      (DivisorReduction.lowerBoundaryWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E'))
      hIc hEcImpl
      (hfacts.valid_lowerPre T hV hO hbal j hj hZImpl)
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj
        (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj)) hdim)
      (hfacts.valid_lowerTop ((T.pullbackAlong Y q h).withBoundary E') hV' hO' hDB' j hjE hZ')
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hjE
        (DivisorReduction.lowerIdealWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E'))
        (DivisorReduction.lowerBoundaryWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E'))) hdim')
  · intro T hV hdim hO hbal hj hcs Y q h hsmImpl hq E' hBEImpl htake hV' hdim' hO' hDB' hjE hcs' hZImpl hZ'
    have := hsmImpl
    exact isPullbackBlowupSequence_restrictToBoundaryDivisor n L hL hbc T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
      (DivisorReduction.lowerBoundaryWithoutBlowup T) Y q h hsmImpl hq E' hjE
      (DivisorReduction.get_eq_comap_get_boundary T j hj Y q h E' hjE htake)
      (DivisorReduction.lowerIdealWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E'))
      (DivisorReduction.lowerBoundaryWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E'))
      (DivisorReduction.lowerIdealWithoutBlowup_withBoundary T Y q h E')
      (DivisorReduction.sameNontrivialBoundary_lowerBoundaryWithoutBlowup T j hj Y q h E' hBEImpl htake hjE)
      (hfacts.valid_lowerTop T hV hO hbal j hj hZImpl)
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T)) hdim)
      (hfacts.valid_lowerTop ((T.pullbackAlong Y q h).withBoundary E') hV' hO' hDB' j hjE hZ')
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hjE
        (DivisorReduction.lowerIdealWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E'))
        (DivisorReduction.lowerBoundaryWithoutBlowup ((T.pullbackAlong Y q h).withBoundary E'))) hdim')
  · intro T hV hdim hO hbal hj hcs Y q h hsmImpl hq E' hBEImpl htake hV' hdim' hO' hDB' hjE hcs' hZImpl hZc
      hZ'
    have := hsmImpl
    have hZImpl_2 : DivisorReduction.containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE ≠ ⊤ := by
      rw [hZ']; exact hZc
    exact isPullbackBlowupSequence_restrictToBoundaryDivisor n L hL hbc T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
      (DivisorReduction.lowerBoundaryAfterBlowup T j hj) Y q h hsmImpl hq E' hjE
      (DivisorReduction.get_eq_comap_get_boundary T j hj Y q h E' hjE htake)
      (DivisorReduction.lowerIdealAfterBlowup ((T.pullbackAlong Y q h).withBoundary E') j hjE)
      (DivisorReduction.lowerBoundaryAfterBlowup ((T.pullbackAlong Y q h).withBoundary E') j hjE)
      (hbc.lowerIdealPre_comap T hV Y q h hq E' hBEImpl j hj hjE htake hV' hO hZ')
      (hbc.boundaryEquiv_restrictedBoundary_comap T hV Y q h hq E' hBEImpl j hj hjE htake hV' hO hZ')
      (hfacts.valid_lowerPre T hV hO hbal j hj hZImpl)
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcs j hj
        (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj)) hdim)
      (hfacts.valid_lowerPre ((T.pullbackAlong Y q h).withBoundary E') hV' hO' hDB' j hjE hZImpl_2)
      (lt_of_lt_of_le (hfacts.lowerTriple_dim_lt ((T.pullbackAlong Y q h).withBoundary E')
        hV' hcs' j hjE
        (DivisorReduction.lowerIdealAfterBlowup ((T.pullbackAlong Y q h).withBoundary E') j hjE)
        (DivisorReduction.lowerBoundaryAfterBlowup ((T.pullbackAlong Y q h).withBoundary E') j hjE)) hdim')

theorem restrictedSmoothPullback_of_isMaxOrderReduction
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u})
    (hdt : DivisorReduction.EmptyPulledBackCenterCompatibility.{u})
    (n : ℕ) (L O : PrincipalizationAssignment.{u}) (hL : IsMaxOrderReduction (fun d => d < n) L O) (j : ℕ) :
    DivisorReduction.RestrictedPrincipalizationSmoothPullback n L j :=
  restrictedSmoothPullback_of_pullbackSmoothOfDimLT hres hfacts hbc hdt n L j
    (pullbackSmoothOfDimLT_of_isMaxOrderReduction n L O hL)

theorem pullbackOfEmptySequence_of_isPullbackSequenceOfBlowups (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (L : PrincipalizationAssignment.{u}) (j : ℕ)
    (hdel : ∀ (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissibleImpl) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.objSpec = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
        (orderAtLeastLocus T.ideal T.mult).Nonempty →
        orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
        ∀ (B' : SequenceOfBlowups Y), B'.length = 0 →
          IsPullbackBlowupSequence h B' (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups)) :
    DivisorReduction.IsPullbackSeqOfEmptyBlowupSeq hres L j :=
  { isPullbackSeq_of_coSupport_empty := hdel
    isPullbackBlowupSequence_2 := fun X X' φ B' B hB' hB =>
      isPullbackBlowupSequence_2 X X' φ B' B hB' hB
    isPullbackSeq_ofMarkedSeq := fun A B φ sAImpl sBImpl hs =>
      isPullbackBlowupSequence_ofMarkedSequence A B φ sAImpl sBImpl hs }

end FunctorialResolution
