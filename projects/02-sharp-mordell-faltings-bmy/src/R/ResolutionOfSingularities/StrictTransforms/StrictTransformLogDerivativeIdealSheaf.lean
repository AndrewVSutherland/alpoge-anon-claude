import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.BlowupChart
import R.ResolutionOfSingularities.StrictTransforms.BlowupChartComputations
import R.ResolutionOfSingularities.StrictTransforms.SmoothCompOfIsBlowupAlongIdealSheaf
import R.ResolutionOfSingularities.StrictTransforms.CoordinateDivisorBlowup
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformChart
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformSubscheme
import R.ResolutionOfSingularities.StrictTransforms.StrictNormalCrossingsBlowup
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.StrictTransforms.BlowupDerivativeIdealBound
import R.ResolutionOfSingularities.LogDerivativeIdeals.ControlledTransformLogDerivativesInCharts
import R.ResolutionOfSingularities.LogDerivativeIdeals.DerivIdealIterate
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheaf
import R.ResolutionOfSingularities.LogDerivativeIdeals.LogDerivativeIdeal
import R.ResolutionOfSingularities.LogDerivativeIdeals.LogDerivativeIdealSheaf
import R.ResolutionOfSingularities.EtaleCoordinates.DerivativeIdealSheafSmoothPullback
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FunctorialResolution

private theorem idealSheafDataEqTop {Y : Scheme.{u}} (U : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal U = ⊤ := by
  simp [Scheme.IdealSheafData.ideal_top]

private theorem pow_ideal_eq_ideal_pow {Y : Scheme.{u}} (A : Y.IdealSheafData)
    (U : Y.affineOpens) : ∀ j : ℕ, (A ^ j).ideal U = A.ideal U ^ j :=
  fun j => congrFun (Scheme.IdealSheafData.ideal_pow A j) U

private theorem restrictIdealEqTop_2 {Y : Scheme.{u}} (U : Y.Opens) :
    restrictIdeal (⊤ : Y.IdealSheafData) U = ⊤ := by
  simp [restrictIdealEqComap]

private theorem idealEqTop_2 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : restrictIdeal D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have h2 : restrictIdeal D V = restrictIdeal (⊤ : Y.IdealSheafData) V := by
    rw [restrictIdealEqTop_2]
    exact h
  rw [ideal_eq_of_restrictIdeal_eq D ⊤ ⟨V, hV⟩ h2, idealSheafDataEqTop]

theorem exists_affineOpen_derivIdealSheafIterate_le_biSup_logDerivIdealSheafIterate
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (hHZ : H ≤ Z) (hπ : IsBlowupAlongIdealSheaf π Z)
    [QuasiCompact (strictTransformOpensToScheme π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      idealSheafData π Z ^ (m - l) * L l = (derivIdealSheafIterate k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (derivIdealSheafIterate k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - l) (L l)).ideal V := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
  show ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (derivIdealSheafIterate k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - l) (L l)).ideal V
  obtain ⟨U, hxU, mm, c, S, aH, a, hZU, hHtop, hHcoord, -, -, -, -⟩ :=
    hsnc.exists_etaleChart_of_cons hx₁
  obtain ⟨U', hHxUExistsEtaleChartLe, hxUImpl, hMatrixIdentity_26, hIsAffineEqHU, -⟩ := exists_etaleChart_le p (π.base x₁) U hxU
  obtain ⟨cUImpl, hZU', hHU'⟩ : ∃ cUImpl : EtaleChart p U' mm, restrictIdeal Z U' = cUImpl.coordIdeal S ∧
      (restrictIdeal H U' = ⊤ ∨ ∃ t : Fin mm, restrictIdeal H U' = cUImpl.coordIdeal {t}) := by
    refine ⟨c.restrictImpl hMatrixIdentity_26, restrictIdeal_eq_restrict_coordIdeal_of_le hMatrixIdentity_26 c Z S hZU, ?_⟩
    cases haHImpl : aH with
    | none => exact Or.inl (FunctorialResolution.restrictIdeal_eq_top_of_le H hMatrixIdentity_26 (hHtop haHImpl))
    | some t =>
        exact Or.inr ⟨t, restrictIdeal_eq_restrict_coordIdeal_of_le hMatrixIdentity_26 c H {t} (hHcoord t haHImpl)⟩
  have hHxUIdentity_2 : x₁ ∈ π ⁻¹ᵁ U' := hxUImpl
  obtain ⟨s, hs, hExistsMemDomainBlowupChartOfIs_2⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π cUImpl S hπ hZU' x₁ hHxUIdentity_2
  obtain ⟨B, hBaff, hDomainIdentity⟩ : ∃ B : BlowupChart π cUImpl S s, IsAffineOpen B.domain ∧ x₁ ∈ B.domain := by
    obtain ⟨V, hVleImpl, hVaff, hxV⟩ :=
      (blowupChartOfIsBlowup π cUImpl S hπ hZU' s hs).exists_isAffineOpen_mem_le_domain x₁ hExistsMemDomainBlowupChartOfIs_2
    refine ⟨(blowupChartOfIsBlowup π cUImpl S hπ hZU' s hs).restrictImpl_2 V hVleImpl, ?_, ?_⟩
    · rw [BlowupChart.restrict_domainImpl]
      exact hVaff
    · rw [BlowupChart.restrict_domainImpl]
      exact hxV
  have hcaseImpl : (strictTransform π Z H).ideal ⟨B.domain, hBaff⟩ = ⊤ ∨
      ∃ t : Fin mm, (strictTransform π Z H).ideal ⟨B.domain, hBaff⟩
          = Ideal.span {B.chartImpl.coordImpl t} ∧ t ≠ s ∧ t ∈ S := by
    rcases hHU' with hHtopU | ⟨t, hHt⟩
    · exact Or.inl (idealEqTop_2 _ hBaff
        (B.restrictIdeal_strictTransform_of_eq_top Z H hHtopU))
    · by_cases htsImpl : t = s
      · subst htsImpl
        exact Or.inl (idealEqTop_2 _ hBaff
          (B.restrictIdeal_strictTransform_coordIdeal_self Z H hs hZU' hHt))
      · have htS : t ∈ S :=
          mem_of_restrictIdeal_eq_coordIdeal_of_le hIsAffineEqHU cUImpl Z H S t hHZ hHt hZU'
            (π.base x₁) hxUImpl hx₁
        refine Or.inr ⟨t, ?_, htsImpl, htS⟩
        rw [B.chartImpl.ideal_eq_span_coord hBaff _ {t}
          (B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZU' t htS htsImpl hHt)]
        simp
  rcases hcaseImpl with hP | ⟨t, hP, htsImpl, htS⟩
  · refine ⟨⟨B.domain, hBaff⟩, hDomainIdentity, ?_⟩
    refine le_trans ?_ (Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - l) (L l)) 0
      (Nat.zero_le n)) _)
    rw [derivIdealSheafIterate_ideal, logDerivIdealSheafIterate_ideal, hP,
      logDerivIdealIterate_top_eq_derivIdealIterate, Nat.sub_zero]
  · refine ⟨⟨B.domain, hBaff⟩, hDomainIdentity, ?_⟩
    let instSImpl : Algebra k Γ(X, U') := sectionsAlgebra k p U'
    let domainSectionsAlgebra : Algebra k Γ(X₁, B.domain) := sectionsAlgebra k (π ≫ p) B.domain
    let instPS : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') := cUImpl.algebra
    let mvPolynomialULift_5 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chartImpl.algebra
    have instST : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      cUImpl.isScalarTowerImpl
    have hMvPolynomialIdentity_134 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chartImpl.isScalarTowerImpl
    have instFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      cUImpl.algebra_formallyEtale hIsAffineEqHU
    have hFormallyEtaleIdentity :
        Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chartImpl.algebra_formallyEtale hBaff
    let instDecEq : DecidableEq (ULift.{u, 0} (Fin mm)) := Classical.decEq _
    have hcoordU : ∀ j : Fin mm,
        EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X, U') ⟨j⟩ = cUImpl.coordImpl j :=
      fun j => cUImpl.etaleCoordinates_coord j
    have hcoordV : ∀ j : Fin mm,
        EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨j⟩ = B.chartImpl.coordImpl j :=
      fun j => B.chartImpl.etaleCoordinates_coord j
    have hBle : B.domain ≤ π ⁻¹ᵁ U' := B.domain_le
    let φ : Γ(X, U') →ₐ[k] Γ(X₁, B.domain) :=
      { ((π.appLE U' B.domain hBle).hom) with
        commutes' := fun x => sectionsAlgebraMap_appLE_apply k p π U' B.domain hBle x }
    obtain ⟨T, hmemT⟩ : ∃ T : Finset (ULift.{u, 0} (Fin mm)),
        ∀ i : ULift.{u, 0} (Fin mm), i ∈ T ↔ i.down ∈ S := by
      refine ⟨S.map ⟨ULift.up, fun x y hxy => by simpa using hxy⟩, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hi
        rw [← hji]
        exact hj
      · intro hi
        exact Finset.mem_map.2 ⟨i.down, hi, rfl⟩
    have hsTImpl : (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (hmemT ⟨s⟩).2 hs
    have hhT : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (hmemT ⟨t⟩).2 htS
    have hhs : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ≠ ⟨s⟩ := fun hh => htsImpl (congrArg ULift.down hh)
    have hinImpl : ∀ i ∈ T, i ≠ (⟨s⟩ : ULift.{u, 0} (Fin mm)) →
        φ (EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i *
            EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rintro ⟨i⟩ hiTImpl hineImpl
      rw [hcoordU, hcoordV, hcoordV]
      exact B.appLE_coord_of_mem i ((hmemT ⟨i⟩).1 hiTImpl) (fun hh => hineImpl (congrArg ULift.up hh))
    have hscImpl : φ (EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X, U')
          (⟨s⟩ : ULift.{u, 0} (Fin mm))) =
        EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rw [hcoordU, hcoordV]
      exact B.appLE_coord_self
    have hout : ∀ i ∉ T,
        φ (EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i := by
      rintro ⟨i⟩ hiTImpl
      rw [hcoordU, hcoordV]
      exact B.appLE_coord_of_not_mem i (fun hh => hiTImpl ((hmemT ⟨i⟩).2 hh))
    have hnzd : EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
        (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
      rw [hcoordV]
      exact coord_mem_nonZeroDivisors hBaff B.chartImpl s
    have hE : (idealSheafData π Z).ideal ⟨B.domain, hBaff⟩
        = Ideal.span {B.chartImpl.coordImpl s} := by
      rw [B.chartImpl.ideal_eq_span_coord hBaff _ {s} (B.restrictIdeal_exceptionalIdeal Z hs hZU')]
      simp
    have hL' : ∀ i ≤ m,
        Ideal.span {EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨s⟩ : ULift.{u, 0} (Fin mm)) ^ (m - i)} * (L i).ideal ⟨B.domain, hBaff⟩ =
          Ideal.map φ (derivIdealIterate k i (A.ideal ⟨U', hIsAffineEqHU⟩)) := by
      intro i hi
      have hmul : (idealSheafData π Z ^ (m - i) * L i).ideal ⟨B.domain, hBaff⟩ =
          (idealSheafData π Z ^ (m - i)).ideal ⟨B.domain, hBaff⟩ *
            (L i).ideal ⟨B.domain, hBaff⟩ := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [hcoordV, ← Ideal.span_singleton_pow, ← hE, ← pow_ideal_eq_ideal_pow, ← hmul,
        hL i hi,
        Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ π ⟨U', hIsAffineEqHU⟩ ⟨B.domain, hBaff⟩ hBle,
        derivIdealSheafIterate_ideal]
      rfl
    have key : derivIdealIterate k n ((L 0).ideal ⟨B.domain, hBaff⟩) ≤
        ⨆ i, ⨆ _ : i ≤ n, logDerivIdealIterate k
          (Ideal.span {EtaleCoordinates_3.coordImpl k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨t⟩ : ULift.{u, 0} (Fin mm))}) (n - i) ((L i).ideal ⟨B.domain, hBaff⟩) :=
      EtaleCoordinates_3.derivIdealIterate_le_iSup_logDerivIdealIterate_controlledTransform
        k (ULift.{u, 0} (Fin mm)) Γ(X, U') Γ(X₁, B.domain) φ T ⟨s⟩ ⟨t⟩
        hsTImpl hinImpl hscImpl hout hnzd hhT hhs (A.ideal ⟨U', hIsAffineEqHU⟩)
        (fun i => (L i).ideal ⟨B.domain, hBaff⟩) m hL' n hn
    rw [hcoordV] at key
    rw [derivIdealSheafIterate_ideal]
    refine le_trans key ?_
    refine iSup_le fun i => ?_
    refine iSup_le fun hi => ?_
    have hreImpl : logDerivIdealIterate k (Ideal.span {B.chartImpl.coordImpl t}) (n - i)
          ((L i).ideal ⟨B.domain, hBaff⟩) =
        (logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - i) (L i)).ideal
          ⟨B.domain, hBaff⟩ := by
      rw [logDerivIdealSheafIterate_ideal, hP]
    rw [hreImpl]
    exact Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - l) (L l)) i hi) _

theorem derivIdealSheafIterate_le_biSup_logDerivIdealSheafIterate_strictTransform
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (hHZ : H ≤ Z) (hπ : IsBlowupAlongIdealSheaf π Z)
    [QuasiCompact (strictTransformOpensToScheme π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      idealSheafData π Z ^ (m - l) * L l = (derivIdealSheafIterate k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
    derivIdealSheafIterate k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - l) (L l) := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hsnc hπ
  show derivIdealSheafIterate k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - l) (L l)
  have main : ∀ y : ↥X₁, ∃ V : X₁.affineOpens, y ∈ V.1 ∧
      (derivIdealSheafIterate k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - l) (L l)).ideal V := by
    intro y
    by_cases hy : π.base y ∈ Z.support
    · exact exists_affineOpen_derivIdealSheafIterate_le_biSup_logDerivIdealSheafIterate
        k p π Z H E hsnc hHZ hπ A m L hL n hn y hy
    · have hyWImpl : y ∈ π ⁻¹ᵁ (Z.support.compl) := hy
      have : IsIso (π ∣_ (Z.support.compl)) :=
        isIso_morphismRestrict_of_isBlowupAlongIdealSheaf hπ (Z.support.compl) (fun x hx => hx)
      obtain ⟨V, hyV, hVW, heq⟩ :=
        exists_affineOpen_comap_derivIdealSheafIterate_eq k p π (Z.support.compl) y hyWImpl n A
      refine ⟨V, hyV, ?_⟩
      have hEV : (idealSheafData π Z).ideal V = ⊤ :=
        idealEqTop_2 _ V.2
          (restrictIdeal_exceptionalIdeal_eq_top_of_le_compl π Z (V : X₁.Opens) hVW)
      have hBoundaryEqCanonicalHeights : ∀ l, l ≤ m →
          (L l).ideal V = ((derivIdealSheafIterate k p l A).comap π).ideal V := by
        intro l hl
        have hx : (idealSheafData π Z ^ (m - l) * L l).ideal V
            = ((derivIdealSheafIterate k p l A).comap π).ideal V := by rw [hL l hl]
        have hmul : (idealSheafData π Z ^ (m - l) * L l).ideal V
            = (idealSheafData π Z ^ (m - l)).ideal V * (L l).ideal V := by
          simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
        rw [hmul, pow_ideal_eq_ideal_pow, hEV, Ideal.top_pow, Ideal.top_mul] at hx
        exact hx
      have h0 : (L 0).ideal V = (A.comap π).ideal V := by
        have h00Impl := hBoundaryEqCanonicalHeights 0 (Nat.zero_le m)
        rwa [derivIdealSheafIterate_zero] at h00Impl
      have hstepImpl : (derivIdealSheafIterate k (π ≫ p) n (L 0)).ideal V = (L n).ideal V := by
        rw [derivIdealSheafIterate_ideal, h0,
          ← derivIdealSheafIterate_ideal k (π ≫ p) n (A.comap π) V, ← heq, ← hBoundaryEqCanonicalHeights n hn]
      rw [hstepImpl]
      have hmono := Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
        logDerivIdealSheafIterate k (π ≫ p) (strictTransform π Z H) (n - l) (L l)) n
        (le_refl n)) V
      rwa [Nat.sub_self, logDerivIdealSheafIterate_zero] at hmono
  exact le_of_forall_exists_affineOpen main

end FunctorialResolution
