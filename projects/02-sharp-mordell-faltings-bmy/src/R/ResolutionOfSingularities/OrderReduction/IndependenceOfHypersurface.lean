import Mathlib
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.FiniteKrullDim
import R.ResolutionOfSingularities.OrderReduction.BlowupSeqComparison
import R.ResolutionOfSingularities.OrderReduction.MaxContactGeometryHypotheses
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

namespace DivisorReductionIndependence

private theorem toSequenceOfBlowups_eq_of_heq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E₁ E₂ : List X.IdealSheafData} (s₁ : MarkedSequenceOfBlowups p I₁ m₁ E₁)
    (s₂ : MarkedSequenceOfBlowups p I₂ m₂ E₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : HEq s₁ s₂) : s₁.toSequenceOfBlowups = s₂.toSequenceOfBlowups := by
  subst hI
  subst hm
  subst hE
  rw [eq_of_heq h]

theorem comapIdentity_28 {A B C : Scheme.{u}} (e : A ⟶ B) (J : B.IdealSheafData)
    (f g : B ⟶ C) (h : J.subschemeι ≫ f = J.subschemeι ≫ g) :
    (J.comap e).subschemeι ≫ (e ≫ f) = (J.comap e).subschemeι ≫ (e ≫ g) := by
  have : IsClosedImmersion (Limits.pullback.fst e J.subschemeι) := inferInstance
  have hkerImpl : J.comap e = Scheme.Hom.ker (Limits.pullback.fst e J.subschemeι) := rfl
  have hc := Limits.pullback.condition (f := e) (g := J.subschemeι)
  have key : Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
      = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by
    calc Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
        = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ f := by rw [Category.assoc]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ f := by rw [hc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ f) := by rw [Category.assoc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ g) := by rw [h]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ g := by rw [Category.assoc]
      _ = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ g := by rw [hc]
      _ = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by rw [Category.assoc]
  rw [hkerImpl, ← kerSubschemeIso_hom_comp (Limits.pullback.fst e J.subschemeι), Category.assoc,
    Category.assoc, key]

theorem le_center_of_center_support_subset (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u}) (T : MarkedIdealWithBoundary.{u}) (s : T.SequenceOfBlowups_2)
    (i : ℕ) (hi : i < s.length) (J : (s.schemeAt i).IdealSheafData)
    (hJImpl : (((s.center i).support : Set ↥(s.schemeAt i))) ⊆ ((J.support : Set ↥(s.schemeAt i)))) :
    J ≤ s.center i :=
  hinImpl.smooth_center_radical T.base (s.schemeAt i) (s.objSpec i ≫ T.objSpec) (s.center i)
    (s.center_smooth i hi) J hJImpl

theorem isAdmissible_and_isStrictPullbackBlowupSeq_of_etale
    (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (P : ℕ → Prop) (hPdown : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : PrincipalizationAssignment.{u}) (hspec : IsBoundaryDivisorReduction P 0 A B)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec, T.IsBalancedImpl hft)
    (hlen : 0 < T.boundary.length)
    (V : Scheme.{u}) (q : V ⟶ Spec (CommRingCat.of T.base)) (ψ : V ⟶ T.scheme)
    (hψ : AlgebraicGeometry.Etale ψ) (hq : AlgebraicGeometry.QuasiCompact q)
    (hcomp : ψ ≫ T.objSpec = q)
    (hcov : orderAtLeastLocus T.ideal T.mult ⊆ Set.range ψ.base) :
    (T.pullbackAlong V q ψ).IsAdmissibleImpl ∧
      IsStrictPullbackBlowupSeq ψ (A (T.pullbackAlong V q ψ)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.objSpec := hV.quasiCompactImpl
  have : AlgebraicGeometry.Smooth T.objSpec := hV.smooth
  have : AlgebraicGeometry.Etale ψ := hψ
  have : AlgebraicGeometry.QuasiCompact q := hq
  have : AlgebraicGeometry.Smooth ψ := inferInstance
  have := hV.isNoetherianImpl
  have : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have hVal : (T.pullbackAlong V q ψ).IsAdmissibleImpl := hinImpl.valid_pullbackAlong T hV V q ψ hcomp
  have hftq : AlgebraicGeometry.LocallyOfFiniteType q := hVal.locallyOfFiniteType
  have hOT : T.IsOrderBoundedByMult := (T.isOrderBoundedByMult_iff).2 hO
  have hP' : P (T.pullbackAlong V q ψ).dim := by
    refine hPdown _ _ ?_ hP
    exact hinImpl.schemeDim_le_of_etale V T.scheme ψ hV.topologicalKrullDim_lt_top
  have hO' : (T.pullbackAlong V q ψ).IsOrderBoundedByMult := by
    rw [MarkedIdealWithBoundary.isOrderBoundedByMult_iff]
    intro x
    exact le_of_eq_of_le (orderAt_comap T.base T.objSpec ψ T.ideal x) (hO _)
  have hbal : IsDerivBalanced T.base T.objSpec T.ideal T.mult := hD hft
  have hDB' : IsDerivBalanced T.base q (T.ideal.comap ψ) T.mult :=
    hinImpl.objSpecEqAlgebraicGeometry T hV V q ψ hcomp hbal
  have hD' : ∀ hft2Impl : AlgebraicGeometry.LocallyOfFiniteType (T.pullbackAlong V q ψ).objSpec,
      (T.pullbackAlong V q ψ).IsBalancedImpl hft2Impl := fun _ => hDB'
  have hj' : 0 < (T.pullbackAlong V q ψ).boundary.length := by
    simpa [MarkedIdealWithBoundary.pullbackAlong_boundary] using hlen
  have hpullImpl : IsPullbackBlowupSequence ψ (A (T.pullbackAlong V q ψ)).toSequenceOfBlowups (A T).toSequenceOfBlowups :=
    hspec.isPullbackBlowupSequence_of_smooth T hV hP hOT (hD _) hlen V q ψ hcomp hVal hP' hO' (hD' _) hj'
  refine ⟨hVal, hinImpl.isStrictPullback V T.scheme ψ _ _ hpullImpl ?_ ?_⟩
  · intro i hi
    exact hspec.center_nonempty T hV hP hOT (hD _) hlen i hi
  · intro i hi x hx
    exact hcov (hinImpl.xMemCenter T hV (A T) i hi x hx)

theorem isomorphic_withBoundary_cons_of_isMaxContactHypersurface
    (hinImpl : OrderReduction.OrderReductionHypotheses_2.{u})
    (P : ℕ → Prop) (hPdown : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : PrincipalizationAssignment.{u}) (hspec : IsBoundaryDivisorReduction P 0 A B)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec, T.IsBalancedImpl hft)
    (hMC : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.objSpec],
      IsMaxContactInvariant T.base T.objSpec T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (hbdImpl : T.boundary = H₁ :: N)
    (hV₂ : (T.withBoundary (H₂ :: N)).IsAdmissibleImpl)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.objSpec],
      IsMaxContactHypersurface T.base T.objSpec T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.objSpec],
      IsMaxContactHypersurface T.base T.objSpec T.ideal T.mult H₂) :
    (A T).toSequenceOfBlowups.IsomorphicImpl_2 (A (T.withBoundary (H₂ :: N))).toSequenceOfBlowups := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.objSpec := hV.quasiCompactImpl
  have : AlgebraicGeometry.Smooth T.objSpec := hV.smooth
  have inStrictNormalCrossingPosition_6 : InStrictNormalCrossingPosition T.objSpec (H₁ :: N) := by
    rw [← hbdImpl]; exact hV.sncImpl
  have inStrictNormalCrossingPosition_5 : InStrictNormalCrossingPosition T.objSpec (H₂ :: N) := hV₂.sncImpl
  obtain ⟨V, ψ₁, ψ₂, hψ₁, hψ₂, hqc, hftq, hcompeq, hCenterMembership, hCenterMembership_2, hidl, hHH, hNN, hmax⟩ :=
    hinImpl.etaleEqualization T.base T.scheme T.objSpec T.ideal T.mult hV.one_le_mult hMC hO
      N H₁ H₂ inStrictNormalCrossingPosition_6 inStrictNormalCrossingPosition_5 hH₁ hH₂
  have : AlgebraicGeometry.Etale ψ₁ := hψ₁
  have : AlgebraicGeometry.Etale ψ₂ := hψ₂
  have : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ T.objSpec) := hqc
  have hWithBoundaryEqObjSpec : ψ₂ ≫ (T.withBoundary (H₂ :: N)).objSpec = ψ₁ ≫ T.objSpec := hcompeq.symm
  obtain ⟨hSubscheme_3, hSubscheme_8⟩ :=
    isAdmissible_and_isStrictPullbackBlowupSeq_of_etale hinImpl P hPdown A B hspec T hV hP hO hD
      (by simp [hbdImpl]) V (ψ₁ ≫ T.objSpec) ψ₁ hψ₁ hqc rfl hCenterMembership
  obtain ⟨hSubscheme_10, hSubscheme_6⟩ :=
    isAdmissible_and_isStrictPullbackBlowupSeq_of_etale hinImpl P hPdown A B hspec (T.withBoundary (H₂ :: N)) hV₂
      (by rw [MarkedIdealWithBoundary.withBoundary_dim]; exact hP) (fun x => hO x) (fun h2 => hD h2)
      (by simp [MarkedIdealWithBoundary.withBoundary_boundary])
      V (ψ₁ ≫ T.objSpec) ψ₂ hψ₂ hqc hWithBoundaryEqObjSpec hCenterMembership_2
  have : AlgebraicGeometry.Smooth (ψ₁ ≫ T.objSpec) := hSubscheme_3.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ T.objSpec) := hftq
  have hbdy : List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N) := by
    rw [hbdImpl]
    simp only [List.map_cons]
    rw [hHH, hNN]
  have hTT : T.pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₁
      = (T.withBoundary (H₂ :: N)).pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₂ := by
    show MarkedIdealWithBoundary.mk T.base V (ψ₁ ≫ T.objSpec) (T.ideal.comap ψ₁) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      = MarkedIdealWithBoundary.mk T.base V (ψ₁ ≫ T.objSpec) (T.ideal.comap ψ₂) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N))
    rw [hidl, hbdy]
  have hDeq : (A (T.pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₁)).toSequenceOfBlowups
      = (A ((T.withBoundary (H₂ :: N)).pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₂)).toSequenceOfBlowups :=
    toSequenceOfBlowups_eq_of_heq _ _ hidl rfl hbdy (congr_arg_heq A hTT)
  rw [← hDeq] at hSubscheme_6
  obtain ⟨c, hc0, hcsucc, hcle⟩ :=
    hinImpl.maxContactChain T.base V (ψ₁ ≫ T.objSpec) (T.ideal.comap ψ₁) T.mult hV.one_le_mult
      (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      (A (T.pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₁))
      (fun i hi => hinImpl.isLocallyNoetherian_schemeAt (T.pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₁) hSubscheme_3
        (A (T.pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₁)) i hi)
      (fun i hi J hJImpl => le_center_of_center_support_subset hinImpl (T.pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₁)
        (A (T.pullbackAlong V (ψ₁ ≫ T.objSpec) ψ₁)) i hi J hJImpl)
  refine SequenceOfBlowups.isomorphic_of_isStrictPullback_same_source (A T).toSequenceOfBlowups
    (A (T.withBoundary (H₂ :: N))).toSequenceOfBlowups hinImpl.liftingImpl hSubscheme_8 hSubscheme_6 ?_ ?_ ?_ ?_ c ?_ hcsucc hcle
  · intro i hi x hx
    exact hCenterMembership (hinImpl.xMemCenter T hV (A T) i hi x hx)
  · intro i hi x hx
    exact hCenterMembership_2 (hinImpl.xMemCenter (T.withBoundary (H₂ :: N)) hV₂
      (A (T.withBoundary (H₂ :: N))) i hi x hx)
  · intro i hi J hJImpl
    exact le_center_of_center_support_subset hinImpl T (A T) i hi J (SetLike.coe_subset_coe.mpr hJImpl)
  · intro i hi J hJImpl
    exact le_center_of_center_support_subset hinImpl (T.withBoundary (H₂ :: N)) (A (T.withBoundary (H₂ :: N))) i hi J
      (SetLike.coe_subset_coe.mpr hJImpl)
  · rw [hc0]
    exact comapIdentity_28 _ _ ψ₁ ψ₂ hmax

end DivisorReductionIndependence

end FunctorialResolution
