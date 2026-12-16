import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Strong resolution of singularities in characteristic 0: there is a resolution rule, assigning a finite sequence of
blowups to every reduced scheme of finite type over a field of characteristic 0, which is a strong resolution (smooth,
proper, an isomorphism over the smooth locus, centers over the singular locus, the preimage of the singular locus a
strict normal crossings divisor) and is compatible with smooth morphisms and with field extensions.
Proved in the source as `FunctorialResolution.strongResolutionOfSingularitiesCharZero` (project 01). -/

namespace ResolutionOfSingularities

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

def IsLocallyGeneratedByNonZeroDivisor {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowupAlongIdealSheaf {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsLocallyGeneratedByNonZeroDivisor (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), IsLocallyGeneratedByNonZeroDivisor (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure SequenceOfBlowups (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  towerImpl : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : towerImpl.obj (op 0) ≅ X
  center : ∀ i : ℕ, (towerImpl.obj (op i)).IdealSheafData
  isBlowup : ∀ i : ℕ, i < length →
    IsBlowupAlongIdealSheaf (towerImpl.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace SequenceOfBlowups

variable {X : Scheme.{u}}

abbrev schemeAt (s : SequenceOfBlowups X) (i : ℕ) : Scheme.{u} := s.towerImpl.obj (op i)

def transitionMapImpl (s : SequenceOfBlowups X) {i i' : ℕ} (h : i ≤ i') : s.schemeAt i' ⟶ s.schemeAt i :=
  s.towerImpl.map (homOfLE h).op

def transitionMapSucc (s : SequenceOfBlowups X) (i : ℕ) : s.schemeAt (i + 1) ⟶ s.schemeAt i :=
  s.transitionMapImpl (Nat.le_succ i)

def objSpec (s : SequenceOfBlowups X) (i : ℕ) : s.schemeAt i ⟶ X :=
  s.transitionMapImpl (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : SequenceOfBlowups X) : Scheme.{u} := s.schemeAt s.length

def lastMap (s : SequenceOfBlowups X) : s.top ⟶ X := s.objSpec s.length

theorem transitionMap_comp_projectionToBase (s : SequenceOfBlowups X) {i i' : ℕ} (h : i ≤ i') :
    s.transitionMapImpl h ≫ s.objSpec i = s.objSpec i' :=
  Eq.trans (Category.assoc (s.transitionMapImpl h) (s.transitionMapImpl (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.transitionMapImpl h ≫ s.transitionMapImpl (Nat.zero_le i) = s.transitionMapImpl (Nat.zero_le i') from
        (s.towerImpl.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def pullbackTransitionMap (s : SequenceOfBlowups X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.objSpec i') ⟶ pullback φ (s.objSpec i) :=
  pullback.map φ (s.objSpec i') φ (s.objSpec i) (𝟙 X') (s.transitionMapImpl h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.objSpec i')).trans (s.transitionMap_comp_projectionToBase h).symm)

def CentersLieOver (s : SequenceOfBlowups X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.objSpec i).base x ∈ S

end SequenceOfBlowups

def smoothLocusComplement {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def reducedInverseImage {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def IsRegularParameterSystem (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def IsStrictNormalCrossingsDivisor {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsRegularParameterSystem (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def IsPullbackBlowupSequence {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SequenceOfBlowups X') (s : SequenceOfBlowups X) :
    Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length →
      @CategoryTheory.Iso Scheme.{u} _ (s'.schemeAt i) (pullback φ (s.objSpec (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.objSpec i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.objSpec (r i)) = s'.objSpec i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.transitionMapSucc i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.pullbackTransitionMap φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i
        = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.objSpec (r i))))

abbrev specMapAlgebraMap (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev baseChangeImpl {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (specMapAlgebraMap k K)

abbrev baseChangeProjection {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : baseChangeImpl p K ⟶ X :=
  pullback.fst p (specMapAlgebraMap k K)

abbrev baseChangeToSpec {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K] :
    baseChangeImpl p K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd p (specMapAlgebraMap k K)

abbrev ResolutionRule : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    SequenceOfBlowups X

def IsStrongResolutionRule (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).lastMap ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).lastMap ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).lastMap f.smoothLocus) ∧
    Dense ((R k X f).lastMap.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).CentersLieOver ((smoothLocusComplement f : TopologicalSpace.Closeds X) : Set X) ∧
    IsStrictNormalCrossingsDivisor (reducedInverseImage (R k X f).lastMap (smoothLocusComplement f))

def IsCompatibleWithSmoothMorphisms (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → IsPullbackBlowupSequence φ (R k X' f') (R k X f)

def IsCompatibleWithFieldExtension (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (baseChangeImpl f K)],
    IsPullbackBlowupSequence (baseChangeProjection f K)
      (R K (baseChangeImpl f K) (baseChangeToSpec f K)) (R k X f)

def StrongResolutionOfSingularitiesCharZero : Prop :=
  ∃ R : ResolutionRule.{u},
    IsStrongResolutionRule R ∧ IsCompatibleWithSmoothMorphisms R ∧ IsCompatibleWithFieldExtension R

def Statement : Prop := StrongResolutionOfSingularitiesCharZero.{u}

end

end

end ResolutionOfSingularities
