import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.EmbeddedResolution.GenericPointImage
import R.BlowupsOfSchemes.EmbeddedResolution.RestrictionToOpens
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FunctorialResolution.OpenImmersionRestriction

structure PointedIrreducibleClosed (W : Scheme.{u}) where
  S : Set ↥W
  xiImpl : ↥W
  pt : ↥W
  closedS : IsClosed S
  irredS : IsIrreducible S
  genericXi : IsGenericPoint xiImpl S
  memPt : pt ∈ S

structure SmoothVanishingHypotheses (V : VanishingAssignment.{u}) : Prop where
  orderAt_vanishing_eq_one : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), orderAt (V W T) x = 1
  charZeroScheme : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p)
  smooth_vanishing_hypersurface : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      IsSmoothDivisor (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((V W T).subschemeι ≫ p) →
        Smooth ((V H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p)))
  smooth_vanishing_opens : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      Smooth ((V U.toScheme S).subschemeι ≫ (U.ι ≫ p))

def SmoothOrderOneCentersIsolated (V : VanishingAssignment.{u}) {k : Type u} [Field k] [CharZero k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∀ C : PointedIrreducibleClosed W, Smooth p → m = 1 →
    Smooth ((V W ⟨C.S, C.closedS⟩).subschemeι ≫ p) →
    (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S) →
    C.xiImpl ∉ (Z.support : Set ↥W) →
    Disjoint C.S Mem →
    (∀ x ∈ C.S, AgreeNear I (V W ⟨C.S, C.closedS⟩) x) →
    C.pt ∈ (Z.support : Set ↥W) → False

theorem subset_support_of_agreeNear {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (W : Scheme.{u}) (N : W.IdealSheafData) (T : Set ↥W) (hT : IsClosed T)
    (hagreeImpl : ∀ x ∈ T, AgreeNear N (V W ⟨T, hT⟩) x) :
    T ⊆ (N.support : Set ↥W) := by
  intro x hx
  rw [mem_support_iff_of_agreeNear hV (hagreeImpl x hx), hV.support_vanishing W ⟨T, hT⟩]
  exact hx

private theorem irreducibleComponents_opens_not_subset_preimage {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (W : Scheme.{u}) (U : W.Opens) (T : Set ↥W) (hT : IsClosed T)
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T) :
    ∀ E ∈ irreducibleComponents ↥(U.toScheme), ¬ E ⊆ U.ι.base ⁻¹' T := by
  intro E hE hsub
  have hEirr : IsIrreducible E := hE.1
  have hrange := hV.range_ι W U
  have hcont : Continuous ⇑U.ι.base := (hV.schemeOpens W U).continuous
  have hmemU : ∀ y : ↥(U.toScheme), U.ι.base y ∈ (U : Set ↥W) := by
    intro y
    rw [← hrange]
    exact Set.mem_range_self y
  obtain ⟨y0Impl, hy0⟩ := hEirr.nonempty
  have himgImpl : IsIrreducible (U.ι.base '' E) := hEirr.image _ hcont.continuousOn
  obtain ⟨ZcImpl, hZpre, hAZ, hZmax⟩ :=
    exists_preirreducible (closure (U.ι.base '' E)) himgImpl.closure.2
  have hZirr : IsIrreducible ZcImpl := ⟨himgImpl.closure.1.mono hAZ, hZpre⟩
  have hZmem : ZcImpl ∈ irreducibleComponents ↥W :=
    ⟨hZirr, fun u hu hZu => (hZmax u hu.2 hZu).le⟩
  have hEZ : E ⊆ U.ι.base ⁻¹' ZcImpl := by
    intro y hy
    exact hAZ (subset_closure ⟨y, hy, rfl⟩)
  have hZU : (ZcImpl ∩ (U : Set ↥W)).Nonempty := ⟨U.ι.base y0Impl, hEZ hy0, hmemU y0Impl⟩
  have hZUirr : IsIrreducible (ZcImpl ∩ (U : Set ↥W)) :=
    FunctorialResolution.isIrreducible_inter_open hZirr (hV.isOpen_opens W U) hZU
  have hsubr : (ZcImpl ∩ (U : Set ↥W)) ⊆ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact Set.inter_subset_right
  have hPirr : IsIrreducible (U.ι.base ⁻¹' (ZcImpl ∩ (U : Set ↥W))) :=
    FunctorialResolution.isIrreducible_preimage_of_isEmbedding (hV.schemeOpens W U) hZUirr hsubr
  have hPeq : U.ι.base ⁻¹' (ZcImpl ∩ (U : Set ↥W)) = U.ι.base ⁻¹' ZcImpl := by
    ext y
    constructor
    · intro hy
      exact hy.1
    · intro hy
      exact ⟨hy, hmemU y⟩
  rw [hPeq] at hPirr
  have hpreimageSub : U.ι.base ⁻¹' ZcImpl ⊆ E := hE.2 hPirr hEZ
  have hZT : ZcImpl ∩ (U : Set ↥W) ⊆ T := by
    rintro x ⟨hxZImpl, hxU⟩
    rw [← hrange] at hxU
    obtain ⟨y, rfl⟩ := hxU
    exact hsub (hpreimageSub hxZImpl)
  have hZcl : IsClosed ZcImpl := isClosed_of_mem_irreducibleComponents ZcImpl hZmem
  refine hcomp ZcImpl hZmem ?_
  rw [← FunctorialResolution.closure_inter_open_eq hZcl hZirr (hV.isOpen_opens W U) hZU]
  exact closure_minimal hZT hT

private theorem orderAt_eq_one_of_agreeNear {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (hG : SmoothVanishingHypotheses V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} (C : PointedIrreducibleClosed W)
    (hp : Smooth p)
    (hsmImpl : Smooth ((V W ⟨C.S, C.closedS⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hagreeImpl : ∀ x ∈ C.S, AgreeNear I (V W ⟨C.S, C.closedS⟩) x)
    {x : ↥W} (hx : x ∈ C.S) : orderAt I x = 1 := by
  rw [hV.orderAt_congr W I (V W ⟨C.S, C.closedS⟩) x (hagreeImpl x hx)]
  exact hG.orderAt_vanishing_eq_one k W p hp ⟨C.S, C.closedS⟩ C.irredS hsmImpl hcomp x hx

theorem false_of_smoothOrderOneCentersIsolated_opens {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (hG : SmoothVanishingHypotheses V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (I Z : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (C : PointedIrreducibleClosed W) (U : W.Opens) (hptU : C.pt ∈ (U : Set ↥W))
    (hIso : SmoothOrderOneCentersIsolated V U.toScheme (U.ι ≫ p) (I.comap U.ι) m
      (U.ι.base ⁻¹' Mem) (Z.comap U.ι))
    (hp : Smooth p) (hm : m = 1)
    (hsmImpl : Smooth ((V W ⟨C.S, C.closedS⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.xiImpl ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (hagreeImpl : ∀ x ∈ C.S, AgreeNear I (V W ⟨C.S, C.closedS⟩) x)
    (hptImpl : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hcont : Continuous ⇑U.ι.base := (hV.schemeOpens W U).continuous
  have hrange := hV.range_ι W U
  have hxiU : C.xiImpl ∈ (U : Set ↥W) :=
    (C.genericXi.mem_open_set_iff (hV.isOpen_opens W U)).mpr ⟨C.pt, C.memPt, hptU⟩
  have hxiR : C.xiImpl ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact hxiU
  have hptR : C.pt ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact hptU
  obtain ⟨y0Impl, hy0⟩ := hxiR
  obtain ⟨y1Impl, hy1⟩ := hptR
  have hIsClosedEqClosedS : IsClosed (U.ι.base ⁻¹' C.S) := C.closedS.preimage hcont
  have hgen' : IsGenericPoint y0Impl (U.ι.base ⁻¹' C.S) :=
    FunctorialResolution.isGenericPoint_preimage_of_isInducing (hV.schemeOpens W U).toIsInducing
      C.genericXi hy0
  have hirr' : IsIrreducible (U.ι.base ⁻¹' C.S) := by
    rw [← hgen']
    exact isIrreducible_singleton.closure
  have hmemPt : y1Impl ∈ U.ι.base ⁻¹' C.S := by
    show U.ι.base y1Impl ∈ C.S
    rw [hy1]
    exact C.memPt
  refine hIso ⟨U.ι.base ⁻¹' C.S, y0Impl, y1Impl, hIsClosedEqClosedS, hirr', hgen', hmemPt⟩
    (hG.charZeroScheme k W p U hp) hm
    (hG.smooth_vanishing_opens k W p U ⟨C.S, C.closedS⟩ ⟨U.ι.base ⁻¹' C.S, hIsClosedEqClosedS⟩ rfl hsmImpl)
    (irreducibleComponents_opens_not_subset_preimage hV W U C.S C.closedS hcomp) ?_ ?_ ?_ ?_
  · intro hmem
    apply hxi
    have h1 : (1 : ℕ∞) ≤ orderAt (Z.comap U.ι) y0Impl :=
      (one_le_orderAt_iff_mem_support (Z.comap U.ι) y0Impl).mpr hmem
    rw [hV.orderAt_comap W U Z y0Impl, hy0] at h1
    exact (one_le_orderAt_iff_mem_support Z C.xiImpl).mp h1
  · rw [Set.disjoint_left]
    intro y hy hy2
    exact (Set.disjoint_left.mp hdisj hy) hy2
  · intro y hy
    have h1 := hV.agreeNear_comap W U I (V W ⟨C.S, C.closedS⟩) y (hagreeImpl _ hy)
    rw [hV.comap_vanishing W ⟨C.S, C.closedS⟩ U ⟨U.ι.base ⁻¹' C.S, hIsClosedEqClosedS⟩ rfl] at h1
    exact h1
  · have h1 : (1 : ℕ∞) ≤ orderAt Z C.pt := (one_le_orderAt_iff_mem_support Z C.pt).mpr hptImpl
    rw [← hy1, ← hV.orderAt_comap W U Z y1Impl] at h1
    exact (one_le_orderAt_iff_mem_support (Z.comap U.ι) y1Impl).mp h1

private theorem false_of_isSmoothDivisor_of_smoothOrderOneCentersIsolated {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (hG : SmoothVanishingHypotheses V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (N Z : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (C : PointedIrreducibleClosed W) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (hptU : C.pt ∈ (U : Set ↥W))
    (hH : IsSmoothDivisor (U.ι ≫ p) H)
    (hNsubH : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hZH : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (J : Option ((H.subscheme).IdealSheafData))
    (hJnone : J = none →
      IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (hJcomp : ∀ JzImpl, J = some JzImpl → NonzeroOnComponents JzImpl)
    (hJloc : ∀ JzImpl, J = some JzImpl → ∀ x : ↥(H.subscheme),
      (H.subschemeι ≫ U.ι).base x ∉ Mem →
      ∃ V' : (H.subscheme).Opens, x ∈ V' ∧
        JzImpl.comap V'.ι = ((N.comap U.ι).comap H.subschemeι).comap V'.ι)
    (ih : ∀ JzImpl, J = some JzImpl →
      SmoothOrderOneCentersIsolated V H.subscheme (H.subschemeι ≫ (U.ι ≫ p)) JzImpl μ
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) ((Z.comap U.ι).comap H.subschemeι))
    (hp : Smooth p) (hm : μ = 1)
    (hsmImpl : Smooth ((V W ⟨C.S, C.closedS⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.xiImpl ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (hagreeImpl : ∀ x ∈ C.S, AgreeNear N (V W ⟨C.S, C.closedS⟩) x)
    (hptImpl : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hxiS : C.xiImpl ∈ C.S := C.genericXi.mem
  have hordxi : orderAt N C.xiImpl = 1 :=
    orderAt_eq_one_of_agreeNear hV hG C hp hsmImpl hcomp hagreeImpl hxiS
  have hxiN : C.xiImpl ∈ (N.support : Set ↥W) :=
    (one_le_orderAt_iff_mem_support N C.xiImpl).mp (le_of_eq hordxi.symm)
  cases hJImpl : J with
  | none =>
    exact false_of_isOpen_preimage_support hV W N Z
      ⟨C.S, C.S, C.xiImpl, C.xiImpl, C.pt, C.closedS, C.closedS, C.irredS, C.irredS, C.genericXi,
        C.genericXi, C.memPt, C.memPt⟩ U H hptU hptImpl hZH hNsubH (hJnone hJImpl) hxi hxiN
  | some JzImpl =>
    have hIH := ih JzImpl hJImpl
    have hxiU : C.xiImpl ∈ (U : Set ↥W) :=
      (C.genericXi.mem_open_set_iff (hV.isOpen_opens W U)).mpr ⟨C.pt, C.memPt, hptU⟩
    have hCsubN : C.S ⊆ (N.support : Set ↥W) :=
      subset_support_of_agreeNear hV W N C.S C.closedS hagreeImpl
    have hsubH : (U.ι.base ⁻¹' C.S) ⊆ (H.support : Set ↥(U.toScheme)) := by
      intro y hy
      apply hNsubH
      rw [FunctorialResolution.comapEqBase]
      exact hCsubN hy
    obtain ⟨y0Impl, hy0⟩ := subschemeEqX hV W U H C.S hsubH C.xiImpl hxiU hxiS
    obtain ⟨y1Impl, hy1⟩ := subschemeEqX hV W U H C.S hsubH C.pt hptU C.memPt
    have hIsClosedEqClosedS : IsClosed ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      isClosedSubscheme hV W U H C.S C.closedS
    have hgen' : IsGenericPoint y0Impl ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      isGenericPointSubscheme hV W U H C.S C.xiImpl C.genericXi y0Impl hy0
    have hirr' : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) := by
      rw [← hgen']
      exact isIrreducible_singleton.closure
    have hmemPt : y1Impl ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      show (H.subschemeι ≫ U.ι).base y1Impl ∈ C.S
      rw [hy1]
      exact C.memPt
    have hagree' : ∀ x ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S,
        AgreeNear JzImpl (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hIsClosedEqClosedS⟩) x := by
      intro x hx
      have h1 : AgreeNear ((N.comap U.ι).comap H.subschemeι)
          (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hIsClosedEqClosedS⟩) x :=
        hV.agreeNear_vanishing_restrict W N U H ⟨C.S, C.closedS⟩
          ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hIsClosedEqClosedS⟩ x rfl hsubH (hagreeImpl _ hx)
      have h2 : AgreeNear JzImpl ((N.comap U.ι).comap H.subschemeι) x :=
        hJloc JzImpl hJImpl x (Set.disjoint_left.mp hdisj hx)
      exact hV.agreeNear_trans H.subscheme JzImpl ((N.comap U.ι).comap H.subschemeι)
        (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hIsClosedEqClosedS⟩) x h2 h1
    have hSubschemeIdentity_2 : ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) ⊆ (JzImpl.support : Set ↥(H.subscheme)) :=
      subset_support_of_agreeNear hV H.subscheme JzImpl ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        hIsClosedEqClosedS hagree'
    have hcompImpl : ∀ E ∈ irreducibleComponents ↥(H.subscheme),
        ¬ E ⊆ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      intro E hE hEsub
      exact hV.not_subset_support_of_nonzeroOnComponents H.subscheme JzImpl (hJcomp JzImpl hJImpl) E hE
        (hEsub.trans hSubschemeIdentity_2)
    have hsupp : ∀ x : ↥(H.subscheme),
        x ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) ↔
          (H.subschemeι ≫ U.ι).base x ∈ (Z.support : Set ↥W) := by
      intro x
      constructor
      · intro hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [FunctorialResolution.comapEqBase] at hx
          exact hx
        have h2 : (U.ι.base (H.subschemeι.base x)) ∈ (Z.support : Set ↥W) := by
          rw [FunctorialResolution.comapEqBase] at h1
          exact h1
        rw [hV.base_comp]
        exact h2
      · intro hx
        rw [hV.base_comp] at hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [FunctorialResolution.comapEqBase]
          exact hx
        rw [FunctorialResolution.comapEqBase]
        exact h1
    have hxiImpl : y0Impl ∉ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      intro hmem
      apply hxi
      have h1 := (hsupp y0Impl).mp hmem
      rw [hy0] at h1
      exact h1
    have hpt' : y1Impl ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      refine (hsupp y1Impl).mpr ?_
      rw [hy1]
      exact hptImpl
    have hdisjImpl : Disjoint ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) := by
      rw [Set.disjoint_left]
      intro x hx hx2
      exact (Set.disjoint_left.mp hdisj hx) hx2
    have hsmooth : Smooth (H.subschemeι ≫ (U.ι ≫ p)) :=
      ((isSmoothDivisor_iff (U.ι ≫ p) H).mp hH).2
    have hsmV : Smooth ((V H.subscheme
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hIsClosedEqClosedS⟩).subschemeι ≫
        (H.subschemeι ≫ (U.ι ≫ p))) :=
      hG.smooth_vanishing_hypersurface k W p U H hH ⟨C.S, C.closedS⟩
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, hIsClosedEqClosedS⟩ rfl hsubH hsmImpl
    exact hIH ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, y0Impl, y1Impl, hIsClosedEqClosedS, hirr', hgen', hmemPt⟩
      hsmooth hm hsmV hcompImpl hxiImpl hdisjImpl hagree' hpt'

theorem smoothOrderOneCentersIsolated_of_principalizationCertificate {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    (hG : SmoothVanishingHypotheses V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : PrincipalizationCertificate W p I m Mem Z) :
    SmoothOrderOneCentersIsolated V W p I m Mem Z := by
  refine PrincipalizationCertificate.rec
    (motive_1 := fun W p I m Mem Z _ => SmoothOrderOneCentersIsolated V W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => SmoothOrderOneCentersIsolated V W p N μ Mem Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hZM C hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
    exact (Set.disjoint_left.mp hdisj C.memPt) (hZM hptImpl)
  · intro W p I m Mem Z hm2Impl C hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
    omega
  · intro W p I m Mem Z M N μ hI hM hmuImpl hZc hcert ih C hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
    have hIN : ∀ x ∈ C.S, AgreeNear I N x := by
      intro x hx
      have hAevalEqRange : x ∉ (M.support : Set ↥W) := fun hmm =>
        (Set.disjoint_left.mp hdisj hx) (hM hmm)
      obtain ⟨Uc, hUcx, hUcdisj⟩ :
          ∃ Uc : W.Opens, x ∈ Uc ∧ Disjoint ((Uc : Set ↥W)) (M.support : Set ↥W) :=
        ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, hAevalEqRange,
          disjoint_compl_left⟩
      refine ⟨Uc, hUcx, ?_⟩
      have hMtop : M.comap Uc.ι = ⊤ := FunctorialResolution.comapEqTop M Uc hUcdisj
      rw [hI, hV.comap_mul W Uc.toScheme Uc.ι M N, hMtop, hV.top_mul]
    have hagreeN : ∀ x ∈ C.S, AgreeNear N (V W ⟨C.S, C.closedS⟩) x := fun x hx =>
      hV.agreeNear_trans W N I (V W ⟨C.S, C.closedS⟩) x (agreeNear_symm (hIN x hx)) (hagreeImpl x hx)
    rcases Nat.lt_or_ge μ 2 with h2 | h2
    · have hmu1 : μ = 1 := by omega
      exact ih C hp hmu1 hsmImpl hcomp hxi hdisj hagreeN hptImpl
    · have hordImpl : orderAt N C.pt = 1 :=
        orderAt_eq_one_of_agreeNear hV hG C hp hsmImpl hcomp hagreeN C.memPt
      have hmem : C.pt ∈ orderAtLeastLocus N μ := hZc hptImpl
      rw [FunctorialResolution.mem_orderAtLeastLocus_iff, hordImpl] at hmem
      have hle : μ ≤ 1 := by exact_mod_cast hmem
      omega
  · intro W p I m Mem Z U hU hcert ih C hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
    have hz : C.pt ∈ Z.support := hptImpl
    exact false_of_smoothOrderOneCentersIsolated_opens hV hG p I Z m Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
  · intro W p N μ Mem Z hZM C hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
    exact (Set.disjoint_left.mp hdisj C.memPt) (hZM hptImpl)
  · intro W p N μ Mem Z hmu2 C hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
    omega
  · intro W p N μ Mem Z U hU hcert ih C hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
    have hz : C.pt ∈ Z.support := hptImpl
    exact false_of_smoothOrderOneCentersIsolated_opens hV hG p N Z μ Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl
  · intro W p N μ Mem Z U hU H hH hNsubH hZH J hJnone hJcomp hJloc hJcert ih C hp hm hsmImpl hcomp hxi
      hdisj hagreeImpl hptImpl
    have hz : C.pt ∈ Z.support := hptImpl
    exact false_of_isSmoothDivisor_of_smoothOrderOneCentersIsolated hV hG p N Z μ Mem C (U C.pt hz) (H C.pt hz) (hU C.pt hz) (hH C.pt hz)
      (hNsubH C.pt hz) (hZH C.pt hz) (J C.pt hz) (hJnone C.pt hz) (hJcomp C.pt hz)
      (hJloc C.pt hz) (fun JzImpl hJImpl => ih C.pt hz JzImpl hJImpl) hp hm hsmImpl hcomp hxi hdisj hagreeImpl hptImpl

end FunctorialResolution.OpenImmersionRestriction
