import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.BlowupChart
import R.ResolutionOfSingularities.StrictTransforms.BlowupChartComputations
import R.ResolutionOfSingularities.StrictTransforms.AffineSpaceCoordinateBlowup
import R.ResolutionOfSingularities.StrictTransforms.SmoothCompOfIsBlowupAlongIdealSheaf
import R.ResolutionOfSingularities.StrictTransforms.CoordinateDivisorBlowup
import R.ResolutionOfSingularities.StrictTransforms.ControlledTransform
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformChart
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformSubscheme
import R.ResolutionOfSingularities.StrictTransforms.StrictNormalCrossingsBlowup
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.StrictTransforms.BlowupDerivativeIdealBound
import R.ResolutionOfSingularities.LogDerivativeIdeals.LogDerivativesInBlowupCharts
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheaf
import R.ResolutionOfSingularities.LogDerivativeIdeals.LogDerivativeIdealSheafOpenImmersion
import R.ResolutionOfSingularities.LogDerivativeIdeals.LogDerivativeIdeal
import R.ResolutionOfSingularities.LogDerivativeIdeals.LogDerivativeIdealSheaf
import R.ResolutionOfSingularities.EtaleCoordinates.DerivativeIdealSheafSmoothPullback
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FunctorialResolution

private theorem ideal_mul_apply {Y : Scheme.{u}} (A B : Y.IdealSheafData) (V : Y.affineOpens) :
    (A * B).ideal V = A.ideal V * B.ideal V := rfl

private theorem ideal_pow_apply {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ)
    (V : Y.affineOpens) : (A ^ n).ideal V = A.ideal V ^ n :=
  congrFun (Scheme.IdealSheafData.ideal_pow A n) V

private theorem ideal_top_eq_top {Y : Scheme.{u}} (V : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal V = ⊤ := by simp

private theorem restrictIdealEqTop_2 {Y : Scheme.{u}} (V : Y.Opens) :
    restrictIdeal (⊤ : Y.IdealSheafData) V = ⊤ := Scheme.IdealSheafData.comap_top _

private theorem idealBound_14 {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B)
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := h V

private theorem ideal_map_congr {R S : Type u} [CommRing R] [CommRing S] {F G : Type u}
    [FunLike F R S] [RingHomClass F R S] [FunLike G R S] [RingHomClass G R S]
    (f : F) (g : G) (h : ∀ x, f x = g x) (I : Ideal R) :
    Ideal.map f I = Ideal.map g I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h x]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← h x]
    exact Ideal.mem_map_of_mem _ hx

private theorem logDerivIdealSheafIterate_congr_hom (k : Type u) [CommRing k]
    [IsNoetherianRing k] {Y : Scheme.{u}} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType q] [LocallyOfFiniteType q'] (h : q = q') (P : Y.IdealSheafData) (r : ℕ)
    (I : Y.IdealSheafData) :
    logDerivIdealSheafIterate k q P r I = logDerivIdealSheafIterate k q' P r I := by
  subst h
  rfl

theorem exists_affineOpen_comap_logDerivIdealSheafIterate_eq (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x₁ : ↥X₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ W)
    (a : ℕ) (P K : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((logDerivIdealSheafIterate k p P a K).comap π).ideal V =
        (logDerivIdealSheafIterate k (π ≫ p) (P.comap π) a (K.comap π)).ideal V := by
  obtain ⟨⟨V, hVaff⟩, hxV, hVU⟩ :
      ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W := by
    apply AlgebraicGeometry.Scheme.exists_affineOpens_mem_le
    exact hx₁
  refine ⟨⟨V, hVaff⟩, hxV, hVU, ?_⟩
  have : IsOpenImmersion (π ∣_ W) := inferInstance
  have : LocallyOfFiniteType (W.ι ≫ p) := inferInstance
  have : LocallyOfFiniteType ((π ∣_ W) ≫ (W.ι ≫ p)) := inferInstance
  have : LocallyOfFiniteType ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) := inferInstance
  have hq : (π ∣_ W) ≫ (W.ι ≫ p) = (π ⁻¹ᵁ W).ι ≫ (π ≫ p) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hP : (P.comap W.ι).comap (π ∣_ W) = (P.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have hKc : (K.comap W.ι).comap (π ∣_ W) = (K.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e1 : ((logDerivIdealSheafIterate k p P a K).comap π).comap (π ⁻¹ᵁ W).ι
      = ((logDerivIdealSheafIterate k p P a K).comap W.ι).comap (π ∣_ W) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e2 : ((logDerivIdealSheafIterate k p P a K).comap W.ι).comap (π ∣_ W)
      = (logDerivIdealSheafIterate k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W) := by
    rw [logDerivIdealSheafIterate_comap_of_isOpenImmersion k p W.ι P K a]
  have e3Impl : (logDerivIdealSheafIterate k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W)
      = logDerivIdealSheafIterate k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
          ((K.comap W.ι).comap (π ∣_ W)) :=
    logDerivIdealSheafIterate_comap_of_isOpenImmersion k (W.ι ≫ p) (π ∣_ W) (P.comap W.ι)
      (K.comap W.ι) a
  have e4 : logDerivIdealSheafIterate k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
        ((K.comap W.ι).comap (π ∣_ W))
      = logDerivIdealSheafIterate k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) := by
    rw [hP, hKc]
    exact logDerivIdealSheafIterate_congr_hom k hq _ _ _
  have e5 : (logDerivIdealSheafIterate k (π ≫ p) (P.comap π) a (K.comap π)).comap (π ⁻¹ᵁ W).ι
      = logDerivIdealSheafIterate k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) :=
    logDerivIdealSheafIterate_comap_of_isOpenImmersion k (π ≫ p) (π ⁻¹ᵁ W).ι (P.comap π) (K.comap π) a
  have hmainImpl : restrictIdeal ((logDerivIdealSheafIterate k p P a K).comap π) (π ⁻¹ᵁ W)
      = restrictIdeal (logDerivIdealSheafIterate k (π ≫ p) (P.comap π) a (K.comap π)) (π ⁻¹ᵁ W) :=
    e1.trans (e2.trans (e3Impl.trans (e4.trans e5.symm)))
  exact ideal_eq_of_restrictIdeal_eq _ _ ⟨V, hVaff⟩ (FunctorialResolution.restrictIdeal_eq_of_le_of_eq hVU hmainImpl)

theorem exists_affineOpen_comap_logDerivIdealSheafIterate_le (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (strictTransformOpensToScheme π Z H)]
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (hHZ : H ≤ Z) (hπ : IsBlowupAlongIdealSheaf π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      ((logDerivIdealSheafIterate k p H a K).comap π).ideal V ≤
        (idealSheafData π Z ^ (c - a) *
            logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) a
              (controlledTransform_2 π Z K c hπ hK)).ideal V := by
  have hsmImpl : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
  obtain ⟨U0Impl, hxU0, m, c0, S, aH, aE, hZ0, hHnone, hHsome, -, -, -, -⟩ :=
    hsnc.exists_etaleChart_of_cons hx₁
  obtain ⟨⟨U, hUaff⟩, hxU, hUU0⟩ :
      ∃ V : X.affineOpens, π.base x₁ ∈ V.1 ∧ V.1 ≤ U0Impl := by
    apply AlgebraicGeometry.Scheme.exists_affineOpens_mem_le
    exact hxU0
  let c1 : EtaleChart p U m := c0.restrictImpl hUU0
  have hZ1 : restrictIdeal Z U = c1.coordIdeal S :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hUU0 c0 Z S hZ0
  have hHxUIdentity : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hsS, hExistsMemDomainBlowupChartOfIs_3⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c1 S hπ hZ1 x₁ hHxUIdentity
  let constantZeroImpl : BlowupChart π c1 S s := blowupChartOfIsBlowup π c1 S hπ hZ1 s hsS
  have hConstantZeroIdentity_8 : x₁ ∈ constantZeroImpl.domain := hExistsMemDomainBlowupChartOfIs_3
  obtain ⟨valueEqZero_27, hHV0affConstantZero, hV0aff, hHV0affConstantZero_2⟩ := constantZeroImpl.exists_isAffineOpen_mem_le_domain x₁ hConstantZeroIdentity_8
  let B : BlowupChart π c1 S s := constantZeroImpl.restrictImpl_2 valueEqZero_27 hHV0affConstantZero
  have hdom : B.domain = valueEqZero_27 := BlowupChart.restrict_domainImpl constantZeroImpl valueEqZero_27 hHV0affConstantZero
  have hBaff : IsAffineOpen B.domain := by rw [hdom]; exact hV0aff
  have hDomainIdentity : x₁ ∈ B.domain := by rw [hdom]; exact hHV0affConstantZero_2
  have hIndepGt_3 : restrictIdeal (idealSheafData π Z) B.domain = B.chartImpl.coordIdeal {s} :=
    B.restrictIdeal_exceptionalIdeal Z hsS hZ1
  have hEideal : (idealSheafData π Z).ideal ⟨B.domain, hBaff⟩
      = Ideal.span {B.chartImpl.coordImpl s} := by
    have h := EtaleChart.ideal_eq_span_coord B.chartImpl hBaff (idealSheafData π Z) {s} hIndepGt_3
    simpa using h
  refine ⟨⟨B.domain, hBaff⟩, hDomainIdentity, ?_⟩
  have hofEqTop : restrictIdeal (strictTransform π Z H) B.domain = ⊤ →
      ((logDerivIdealSheafIterate k p H a K).comap π).ideal ⟨B.domain, hBaff⟩ ≤
        (idealSheafData π Z ^ (c - a) *
            logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) a
              (controlledTransform_2 π Z K c hπ hK)).ideal ⟨B.domain, hBaff⟩ := by
    intro hST
    have hST2 : restrictIdeal (strictTransform π Z H) B.domain
        = restrictIdeal (⊤ : X₁.IdealSheafData) B.domain := by
      rw [hST, restrictIdealEqTop_2]
    have hST' : (strictTransform π Z H).ideal ⟨B.domain, hBaff⟩ = ⊤ :=
      (ideal_eq_of_restrictIdeal_eq _ _ ⟨B.domain, hBaff⟩ hST2).trans (ideal_top_eq_top _)
    have h1 : (logDerivIdealSheafIterate k p H a K).ideal ⟨U, hUaff⟩ ≤
        (derivIdealSheafIterate k p a K).ideal ⟨U, hUaff⟩ :=
      idealBound_14 (logDerivIdealSheafIterate_le_derivIdealSheafIterate k p H a K) _
    have h2 : ((logDerivIdealSheafIterate k p H a K).comap π).ideal ⟨B.domain, hBaff⟩ ≤
        ((derivIdealSheafIterate k p a K).comap π).ideal ⟨B.domain, hBaff⟩ := by
      rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (logDerivIdealSheafIterate k p H a K) π
          ⟨U, hUaff⟩ ⟨B.domain, hBaff⟩ B.domain_le,
        Scheme.IdealSheafData.comap_ideal_eq_map_appLE (derivIdealSheafIterate k p a K) π
          ⟨U, hUaff⟩ ⟨B.domain, hBaff⟩ B.domain_le]
      exact Ideal.map_mono h1
    have h3 := comap_derivIdealSheafIterate_le_exceptionalIdeal_pow_mul k p π Z (H :: E) hsnc hπ
      K c hK a ha
    refine le_trans h2 (le_trans (idealBound_14 h3 ⟨B.domain, hBaff⟩) (le_of_eq ?_))
    rw [ideal_mul_apply, ideal_mul_apply, logDerivIdealSheafIterate_ideal, derivIdealSheafIterate_ideal,
      hST', logDerivIdealIterate_top_eq_derivIdealIterate]
  cases haHImpl : aH with
  | none =>
      have hHUImpl : restrictIdeal H U = ⊤ := restrictIdeal_eq_top_of_le H hUU0 (hHnone haHImpl)
      exact hofEqTop (B.restrictIdeal_strictTransform_of_eq_top Z H hHUImpl)
  | some t =>
      have hHUImpl : restrictIdeal H U = c1.coordIdeal {t} :=
        restrictIdeal_eq_restrict_coordIdeal_of_le hUU0 c0 H {t} (hHsome t haHImpl)
      by_cases htsImpl : t = s
      · subst htsImpl
        exact hofEqTop (B.restrictIdeal_strictTransform_coordIdeal_self Z H hsS hZ1 hHUImpl)
      · have htS : t ∈ S :=
          mem_of_restrictIdeal_eq_coordIdeal_of_le hUaff c1 Z H S t hHZ hHUImpl hZ1 (π.base x₁) hxU hx₁
        have hRestrictIdealEqChart : restrictIdeal (strictTransform π Z H) B.domain = B.chartImpl.coordIdeal {t} :=
          B.restrictIdeal_strictTransform_of_mem_of_ne Z H hsS hZ1 t htS htsImpl hHUImpl
        have hHideal : H.ideal ⟨U, hUaff⟩ = Ideal.span {c1.coordImpl t} := by
          have h := EtaleChart.ideal_eq_span_coord c1 hUaff H {t} hHUImpl
          simpa using h
        have hSTideal : (strictTransform π Z H).ideal ⟨B.domain, hBaff⟩
            = Ideal.span {B.chartImpl.coordImpl t} := by
          have h := EtaleChart.ideal_eq_span_coord B.chartImpl hBaff (strictTransform π Z H) {t} hRestrictIdealEqChart
          simpa using h
        let algU : Algebra k Γ(X, U) := sectionsAlgebra k p U
        let algB : Algebra k Γ(X₁, B.domain) := sectionsAlgebra k (π ≫ p) B.domain
        have hcomm : ∀ r : k,
            (π.appLE U B.domain B.domain_le).hom (sectionsAlgebraMap k p U r)
              = sectionsAlgebraMap k (π ≫ p) B.domain r :=
          sectionsAlgebraMap_appLE_apply k p π U B.domain B.domain_le
        let φ : Γ(X, U) →ₐ[k] Γ(X₁, B.domain) :=
          { toRingHom := (π.appLE U B.domain B.domain_le).hom
            commutes' := hcomm }
        have hφ : ∀ x, φ x = (π.appLE U B.domain B.domain_le).hom x := fun _ => rfl
        have hmapRestrict : ∀ I : Ideal Γ(X, U),
            Ideal.map φ I = Ideal.map (π.appLE U B.domain B.domain_le).hom I :=
          fun I => ideal_map_congr φ (π.appLE U B.domain B.domain_le).hom hφ I
        have hcoordU : ∀ i : ULift.{u} (Fin m),
            @EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i
              = c1.coordImpl i.down :=
          fun i => EtaleChart.etaleCoordinates_coord c1 i.down
        have hcoordW : ∀ i : ULift.{u} (Fin m),
            @EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.chartImpl.algebra i
              = B.chartImpl.coordImpl i.down :=
          fun i => EtaleChart.etaleCoordinates_coord B.chartImpl i.down
        have hcoordUt : @EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
            (ULift.up t) = c1.coordImpl t := EtaleChart.etaleCoordinates_coord c1 t
        have hcoordWt : @EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chartImpl.algebra (ULift.up t) = B.chartImpl.coordImpl t :=
          EtaleChart.etaleCoordinates_coord B.chartImpl t
        have hcoordWs : @EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chartImpl.algebra (ULift.up s) = B.chartImpl.coordImpl s :=
          EtaleChart.etaleCoordinates_coord B.chartImpl s
        have hinImpl : ∀ i ∈ uliftFinset m S, i ≠ (ULift.up s : ULift.{u} (Fin m)) →
            φ (@EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              (@EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.chartImpl.algebra i) *
                (@EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.chartImpl.algebra (ULift.up s)) := by
          intro i hi hNeInProof
          rw [hcoordU i, hcoordW i, hcoordW (ULift.up s), hφ]
          exact B.appLE_coord_of_mem i.down (down_mem_of_mem_uliftFinset hi)
            (fun h => hNeInProof (congrArg ULift.up h))
        have hself : φ (@EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
              (ULift.up s))
            = @EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.chartImpl.algebra
              (ULift.up s) := by
          rw [hcoordU (ULift.up s), hcoordW (ULift.up s), hφ]
          exact B.appLE_coord_self
        have hout : ∀ i ∉ uliftFinset m S,
            φ (@EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              @EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.chartImpl.algebra i := by
          intro i hi
          rw [hcoordU i, hcoordW i, hφ]
          exact B.appLE_coord_of_not_mem i.down (fun h => hi (up_mem_uliftFinset h))
        have hnzd : (@EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chartImpl.algebra (ULift.up s)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
          rw [hcoordWs]
          exact coord_mem_nonZeroDivisors hBaff B.chartImpl s
        have hJImpl : Ideal.map φ (K.ideal ⟨U, hUaff⟩) ≤
            Ideal.span {(@EtaleCoordinates_3.coordImpl k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.chartImpl.algebra (ULift.up s)) ^ c} *
              (controlledTransform_2 π Z K c hπ hK).ideal ⟨B.domain, hBaff⟩ := by
          rw [hcoordWs, hmapRestrict]
          refine le_of_eq ?_
          rw [← Ideal.span_singleton_pow, ← hEideal, ← ideal_pow_apply, ← ideal_mul_apply,
            exceptionalIdeal_pow_mul_controlledTransform π Z K c hπ hK]
          exact (Scheme.IdealSheafData.comap_ideal_eq_map_appLE K π ⟨U, hUaff⟩
            ⟨B.domain, hBaff⟩ B.domain_le).symm
        have key := @EtaleCoordinates_3.map_logDerivIdealIterate_le_span_pow_mul k _ (ULift.{u} (Fin m))
          (Classical.decEq (ULift.{u} (Fin m)))
          Γ(X, U) _ (sectionsAlgebra k p U) c1.algebra c1.isScalarTowerImpl
          (c1.algebra_formallyEtale hUaff)
          Γ(X₁, B.domain) _ (sectionsAlgebra k (π ≫ p) B.domain) B.chartImpl.algebra
          B.chartImpl.isScalarTowerImpl (B.chartImpl.algebra_formallyEtale hBaff)
          φ (uliftFinset m S) (ULift.up s) _
          hinImpl hself hout (up_mem_uliftFinset hsS) hnzd (ULift.up t) (up_mem_uliftFinset htS)
          (fun h => htsImpl (congrArg ULift.down h))
          (K.ideal ⟨U, hUaff⟩) ((controlledTransform_2 π Z K c hπ hK).ideal ⟨B.domain, hBaff⟩)
          c hJImpl a ha
        rw [hcoordUt, hcoordWs, hcoordWt, hmapRestrict] at key
        rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (logDerivIdealSheafIterate k p H a K) π
            ⟨U, hUaff⟩ ⟨B.domain, hBaff⟩ B.domain_le,
          logDerivIdealSheafIterate_ideal, hHideal, ideal_mul_apply, ideal_pow_apply, hEideal,
          logDerivIdealSheafIterate_ideal, hSTideal, Ideal.span_singleton_pow]
        exact key

theorem comap_logDerivIdealSheafIterate_le_exceptionalIdeal_pow_mul (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (strictTransformOpensToScheme π Z H)]
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (hHZ : H ≤ Z) (hπ : IsBlowupAlongIdealSheaf π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
    (logDerivIdealSheafIterate k p H a K).comap π ≤
      idealSheafData π Z ^ (c - a) *
        logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) a
          (controlledTransform_2 π Z K c hπ hK) := by
  have hsmImpl : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
  refine le_of_forall_exists_affineOpen ?_
  intro y
  by_cases hy : π.base y ∈ Z.support
  · exact exists_affineOpen_comap_logDerivIdealSheafIterate_le k p π Z H E hsnc hHZ hπ K c hK a ha
      y hy
  · have : IsIso (π ∣_ Z.support.compl) :=
      isIso_morphismRestrict_of_isBlowupAlongIdealSheaf hπ Z.support.compl (fun x hx => hx)
    have hyWImpl : y ∈ π ⁻¹ᵁ Z.support.compl := hy
    obtain ⟨V, hyV, hVW, heq⟩ :=
      exists_affineOpen_comap_logDerivIdealSheafIterate_eq k p π Z.support.compl y hyWImpl a H K
    have hEV2 : restrictIdeal (idealSheafData π Z) V.1
        = restrictIdeal (⊤ : X₁.IdealSheafData) V.1 := by
      rw [restrictIdeal_exceptionalIdeal_eq_top_of_le_compl π Z V.1 hVW, restrictIdealEqTop_2]
    have hEV : (idealSheafData π Z).ideal V = ⊤ :=
      (ideal_eq_of_restrictIdeal_eq _ _ V hEV2).trans (ideal_top_eq_top _)
    have hSTV : (strictTransform π Z H).ideal V = (H.comap π).ideal V :=
      ideal_eq_of_restrictIdeal_eq _ _ V
        (restrictIdeal_strictTransform_eq_comap_of_le_compl π Z H V.1 hVW)
    have hCTV : (controlledTransform_2 π Z K c hπ hK).ideal V = (K.comap π).ideal V := by
      have h := congrArg (fun A : X₁.IdealSheafData => A.ideal V)
        (exceptionalIdeal_pow_mul_controlledTransform π Z K c hπ hK)
      simp only [ideal_mul_apply, ideal_pow_apply, hEV] at h
      rw [← Ideal.one_eq_top, one_pow, one_mul] at h
      exact h
    have hfinalImpl : (idealSheafData π Z ^ (c - a) *
          logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) a
            (controlledTransform_2 π Z K c hπ hK)).ideal V
        = (logDerivIdealSheafIterate k (π ≫ p) (H.comap π) a (K.comap π)).ideal V := by
      rw [ideal_mul_apply, ideal_pow_apply, hEV, ← Ideal.one_eq_top, one_pow, one_mul,
        logDerivIdealSheafIterate_ideal, logDerivIdealSheafIterate_ideal, hSTV, hCTV]
    exact ⟨V, hyV, le_of_eq (heq.trans hfinalImpl.symm)⟩

theorem haveIAlgebraicGeometry (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (strictTransformOpensToScheme π Z H)]
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (hHZ : H ≤ Z) (hπ : IsBlowupAlongIdealSheaf π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (hLogDerivIdealSheafIterateLePow : logDerivIdealSheafIterate k p H a K ≤ Z ^ (c - a)) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
    controlledTransform_2 π Z (logDerivIdealSheafIterate k p H a K) (c - a) hπ hLogDerivIdealSheafIterateLePow ≤
      logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) a
        (controlledTransform_2 π Z K c hπ hK) := by
  have hsmImpl : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
  have hECImpl : IsLocallyGeneratedByNonZeroDivisor (idealSheafData π Z) := hπ.1
  refine (hECImpl.pow (c - a)).le_of_mul_le_mul ?_
  rw [exceptionalIdeal_pow_mul_controlledTransform π Z (logDerivIdealSheafIterate k p H a K) (c - a) hπ hLogDerivIdealSheafIterateLePow]
  exact comap_logDerivIdealSheafIterate_le_exceptionalIdeal_pow_mul k p π Z H E hsnc hHZ hπ K c hK
    a ha

end FunctorialResolution
