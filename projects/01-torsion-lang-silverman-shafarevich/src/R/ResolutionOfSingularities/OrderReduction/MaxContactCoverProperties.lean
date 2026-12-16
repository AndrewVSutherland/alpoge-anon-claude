import Mathlib
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.IsClopenIrreducibleComponentOfSmooth
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.OrderReduction.TunedSheafBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

structure MaxContactCoverProperties : Prop where
  strictTransform_admissible :
    ∀ (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.IsLocallyNoetherian P₁]
      (π : P₁ ⟶ P) [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
      (Z : P.IdealSheafData) (E : List P.IdealSheafData),
      HasStrictNormalCrossingsWith p Z E → IsBlowupAlongIdealSheaf π Z →
      ∀ (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ), 1 ≤ μ →
        (∀ x : ↥P, orderAt A x ≤ (μ : ℕ∞)) →
        (Z.support : Set ↥P) ⊆ orderAtLeastLocus A μ →
        idealSheafData π Z ^ μ * A₁ = A.comap π →
        ∀ H : P.IdealSheafData, IsMaxContactHypersurface k p A μ H →
          IsMaxContactHypersurface k (π ≫ p) A₁ μ (strictTransform π Z H)
  coSupport_le_preimage :
    ∀ {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData), IsBlowupAlongIdealSheaf π Z →
      ∀ (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData) (μ : ℕ),
        idealSheafData π Z ^ μ * A₁ = A.comap π →
        (Z.support : Set ↥X) ⊆ orderAtLeastLocus A μ →
        orderAtLeastLocus A₁ μ ⊆ (⇑π.base) ⁻¹' orderAtLeastLocus A μ
  schemeDim_level_le :
    ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → ∀ (s : T.SequenceOfBlowups_2) (i : ℕ), i ≤ s.toSequenceOfBlowups.length →
      krullDimSucc (s.toSequenceOfBlowups.schemeAt i) ≤ T.dim
  exists_goodCover :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl),
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∃ D : MaxContactReduction.FiniteOpenCoverWithIdeals T,
        MaxContactReduction.IsMaxContactCover T D hvImpl.locallyOfFiniteType
          (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T)
  hasSNCWith_cons :
    ∀ (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] (Z H : P.IdealSheafData) (N : List P.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      InStrictNormalCrossingPosition p (H :: N) → HasStrictNormalCrossingsWith p Z N → H ≤ Z →
      HasStrictNormalCrossingsWith p Z (H :: N)
  valid_level :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (s : T.SequenceOfBlowups_2) (i : ℕ), i ≤ s.toSequenceOfBlowups.length →
      (T.existsLogCard s i).IsAdmissibleImpl
  orderAt_level_le :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (s : T.SequenceOfBlowups_2) (i : ℕ), i ≤ s.toSequenceOfBlowups.length →
        ∀ x : ↥(s.toSequenceOfBlowups.schemeAt i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞)
  krullDimSuccLeDim :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl),
      krullDimSucc (MaxContactCoverData.coverTriple T hvImpl).scheme ≤ T.dim
  coverTriple_valid :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl),
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
        (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T) →
      (MaxContactCoverData.coverTriple T hvImpl).IsAdmissibleImpl
  coverContact_admissible :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl),
      MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
        (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T) →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType (MaxContactCoverData.coverTriple T hvImpl).objSpec],
        IsMaxContactHypersurface (MaxContactCoverData.coverTriple T hvImpl).base
          (MaxContactCoverData.coverTriple T hvImpl).objSpec
          (MaxContactCoverData.coverTriple T hvImpl).ideal (MaxContactCoverData.tunedMult T)
          (MaxContactCoverData.coverMaxContactIdeal T hvImpl)
  coverContact_snc :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl),
      MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
        (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T) →
      InStrictNormalCrossingPosition (MaxContactCoverData.coverTriple T hvImpl).objSpec
        [MaxContactCoverData.coverMaxContactIdeal T hvImpl]
  tuning : TunedSheafProperties.{u}

theorem MaxContactCoverProperties.krullDimSucc_schemeAt_le_dim (hf : MaxContactCoverProperties.{u}) {S : MarkedIdealWithBoundary.{u}} (hvImpl : S.IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    krullDimSucc (s.obj i) ≤ S.dim :=
  hf.schemeDim_level_le S hvImpl s.toMarkedSequenceOfBlowups i (by simpa using hi)

theorem MaxContactCoverProperties.derivedTriple_dim_le (hf : MaxContactCoverProperties.{u}) {T S : MarkedIdealWithBoundary.{u}} (hvImpl : S.IsAdmissibleImpl)
    (s : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.objSpec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (hdim : S.dim ≤ T.dim) :
    (MaxContactCoverData.derivedTriple S s hft extra keep).dim ≤ T.dim :=
  le_trans (hf.krullDimSucc_schemeAt_le_dim hvImpl s s.length le_rfl) hdim

private theorem isMaxContactHypersurface_of_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p q : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType q] (h : p = q) {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (hH : IsMaxContactHypersurface k p A m H) :
    IsMaxContactHypersurface k q A m H := by
  subst h
  exact hH

theorem MaxContactCoverProperties.isMaxContactHypersurface_strictTransform_succ (hf : MaxContactCoverProperties.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hvImpl : T.IsAdmissibleImpl) (hordImpl : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i < s.toSequenceOfBlowups.length)
    [AlgebraicGeometry.LocallyOfFiniteType (s.projectionToSpec i)]
    [AlgebraicGeometry.LocallyOfFiniteType (s.projectionToSpec (i + 1))]
    (H : (s.toSequenceOfBlowups.schemeAt i).IdealSheafData)
    (hH : IsMaxContactHypersurface T.base (s.projectionToSpec i) (s.ideal i) T.mult H) :
    IsMaxContactHypersurface T.base (s.projectionToSpec (i + 1)) (s.ideal (i + 1)) T.mult
      (strictTransform (s.toSequenceOfBlowups.transitionMapSucc i) (s.toSequenceOfBlowups.center i) H) := by
  have hi' : i ≤ s.toSequenceOfBlowups.length := le_of_lt hi
  have hviImpl := hf.valid_level T hvImpl s i hi'
  have hvi1 := hf.valid_level T hvImpl s (i + 1) hi
  have : CharZero T.base := hvImpl.charZero
  have : AlgebraicGeometry.Smooth (s.projectionToSpec i) := hviImpl.smooth
  have hno : AlgebraicGeometry.IsNoetherian (s.toSequenceOfBlowups.schemeAt (i + 1)) := hvi1.isNoetherianImpl
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toSequenceOfBlowups.schemeAt (i + 1)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFiniteType
      (s.toSequenceOfBlowups.transitionMapSucc i ≫ s.projectionToSpec i) := by
    rw [← MarkedSequenceOfBlowups.projectionToSpec_succ]
    infer_instance
  have hsnc : HasStrictNormalCrossingsWith (s.projectionToSpec i) (s.toSequenceOfBlowups.center i) (s.boundary i) := by
    rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
    exact s.center_snc i hi
  have key := hf.strictTransform_admissible T.base (s.projectionToSpec i)
    (s.toSequenceOfBlowups.transitionMapSucc i) (s.toSequenceOfBlowups.center i) (s.boundary i) hsnc
    (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism i hi) (s.ideal i) (s.ideal (i + 1)) T.mult
    hvImpl.one_le_mult (hf.orderAt_level_le T hvImpl hordImpl s i hi') (s.center_order i hi)
    (s.ideal_succ i hi) H hH
  exact isMaxContactHypersurface_of_eq (MarkedSequenceOfBlowups.projectionToSpec_succ s i).symm key

theorem MaxContactCoverProperties.hasStrictNormalCrossingsWith_cons_of_le_center (hf : MaxContactCoverProperties.{u}) {T : MarkedIdealWithBoundary.{u}}
    (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i < s.toSequenceOfBlowups.length)
    [AlgebraicGeometry.Smooth (s.projectionToSpec i)]
    (H : (s.toSequenceOfBlowups.schemeAt i).IdealSheafData)
    (N : List (s.toSequenceOfBlowups.schemeAt i).IdealSheafData)
    (hsnc : InStrictNormalCrossingPosition (s.projectionToSpec i) (H :: N))
    (hZN : HasStrictNormalCrossingsWith (s.projectionToSpec i) (s.toSequenceOfBlowups.center i) N)
    (hHZ : H ≤ s.toSequenceOfBlowups.center i) :
    HasStrictNormalCrossingsWith (s.projectionToSpec i) (s.toSequenceOfBlowups.center i) (H :: N) := by
  have hsmImpl : AlgebraicGeometry.Smooth
      ((s.toSequenceOfBlowups.center i).subschemeι ≫ s.projectionToSpec i) := by
    rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
    exact s.center_smooth i hi
  exact hf.hasSNCWith_cons T.base (s.projectionToSpec i) (s.toSequenceOfBlowups.center i) H N hsmImpl hsnc hZN hHZ

theorem jLeZ {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z J : P.IdealSheafData)
    (hZImpl : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsupp : (Z.support : Set ↥P) ⊆ (J.support : Set ↥P)) :
    J ≤ Z := by
  have hZ' : Scheme.IdealSheafData.vanishingIdeal Z.support = Z :=
    schemeEqZ p Z hZImpl
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsupp
  have hgcImpl := Scheme.IdealSheafData.gc (X := P) J Z.support
  have h2 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := hgcImpl.mp hle
  rw [hZ'] at h2
  exact h2

theorem MaxContactCoverProperties.jLeCenter (hf : MaxContactCoverProperties.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hvImpl : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) (i : ℕ) (hi : i < s.toSequenceOfBlowups.length)
    (J : (s.toSequenceOfBlowups.schemeAt i).IdealSheafData)
    (hsupp : ((s.toSequenceOfBlowups.center i).support : Set ↥(s.toSequenceOfBlowups.schemeAt i))
      ⊆ (J.support : Set ↥(s.toSequenceOfBlowups.schemeAt i))) :
    J ≤ s.toSequenceOfBlowups.center i := by
  have : CharZero T.base := hvImpl.charZero
  have hsmImpl : AlgebraicGeometry.Smooth (s.projectionToSpec i) :=
    (hf.valid_level T hvImpl s i (le_of_lt hi)).smooth
  have hc : AlgebraicGeometry.Smooth
      ((s.toSequenceOfBlowups.center i).subschemeι ≫ s.projectionToSpec i) := by
    rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
    exact s.center_smooth i hi
  exact jLeZ (s.projectionToSpec i) (s.toSequenceOfBlowups.center i) J hc hsupp

theorem MaxContactCoverProperties.hasReducedCenters (hf : MaxContactCoverProperties.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hvImpl : T.IsAdmissibleImpl) (s : T.SequenceOfBlowups_2) : HasReducedCenters s := by
  intro i hi
  exact fun J hsupp => hf.jLeCenter hvImpl s i hi J hsupp

theorem MaxContactCoverProperties.hasReducedCentersToMarkedSequence (hf : MaxContactCoverProperties.{u}) {S : MarkedIdealWithBoundary.{u}}
    (hvImpl : S.IsAdmissibleImpl) (u : MarkedBlowupSequenceData S.objSpec S.ideal S.mult S.boundary) :
    HasReducedCenters u.toMarkedSequenceOfBlowups :=
  hf.hasReducedCenters hvImpl u.toMarkedSequenceOfBlowups

end FunctorialResolution
