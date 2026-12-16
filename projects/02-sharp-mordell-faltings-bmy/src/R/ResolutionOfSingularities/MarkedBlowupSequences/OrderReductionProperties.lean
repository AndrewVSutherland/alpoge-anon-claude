import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.OrderReduction.OrderCertificateMonoOfSubset
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

def kerSubschemeIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] : (Scheme.Hom.ker f).subscheme ≅ X :=
  (asIso (Scheme.Hom.toImage f)).symm

theorem kerSubschemeIso_hom_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (kerSubschemeIso f).hom ≫ f = (Scheme.Hom.ker f).subschemeι := by
  have key := IsIso.inv_hom_id_assoc (Scheme.Hom.toImage f) (Scheme.Hom.imageι f)
  rw [Scheme.Hom.toImage_imageι] at key
  exact key

theorem kerSubschemeIso_inv_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (kerSubschemeIso f).inv ≫ (Scheme.Hom.ker f).subschemeι = f := by
  rw [← kerSubschemeIso_hom_comp f, Iso.inv_hom_id_assoc]

namespace MarkedIdealWithBoundary

def pullbackAlong (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) : MarkedIdealWithBoundary.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  objSpec := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map (fun D => D.comap h)

@[simp] theorem pullbackAlong_baseField (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).base = T.base := rfl

@[simp] theorem pullbackAlong_scheme (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).scheme = Y := rfl

@[simp] theorem pullbackAlong_mult (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).mult = T.mult := rfl

theorem pullbackAlong_structureMorphism (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).objSpec = q := rfl

theorem pullbackAlong_ideal (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).ideal = T.ideal.comap h := rfl

theorem pullbackAlong_boundary (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).boundary = T.boundary.map (fun D => D.comap h) := rfl

def baseChangeImpl (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    MarkedIdealWithBoundary.{u} where
  base := L
  scheme := pullback T.objSpec (specMapOfFieldHom T.base L f)
  objSpec := pullback.snd T.objSpec (specMapOfFieldHom T.base L f)
  ideal := T.ideal.comap (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
  mult := T.mult
  boundary :=
    T.boundary.map (fun D => D.comap (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)))

@[simp] theorem baseChange_baseField (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.baseChangeImpl L f).base = L := rfl

@[simp] theorem baseChange_mult (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.baseChangeImpl L f).mult = T.mult := rfl

theorem baseChange_scheme (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChangeImpl L f).scheme = pullback T.objSpec (specMapOfFieldHom T.base L f) := rfl

theorem baseChange_structureMorphism (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChangeImpl L f).objSpec = pullback.snd T.objSpec (specMapOfFieldHom T.base L f) := rfl

theorem baseChange_ideal (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChangeImpl L f).ideal =
      T.ideal.comap (pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) := rfl

theorem baseChange_boundary (T : MarkedIdealWithBoundary.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChangeImpl L f).boundary =
      T.boundary.map
        (fun D => D.comap (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))) := rfl

def subst (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (J : Y.IdealSheafData) (E : List Y.IdealSheafData) : MarkedIdealWithBoundary.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  objSpec := q
  ideal := J
  mult := T.mult
  boundary := E

@[simp] theorem withSchemeIdealBoundary_baseField (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).base = T.base := rfl

@[simp] theorem withSchemeIdealBoundary_scheme (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).scheme = Y := rfl

@[simp] theorem withSchemeIdealBoundary_mult (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).mult = T.mult := rfl

theorem withSchemeIdealBoundary_structureMorphism (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).objSpec = q := rfl

theorem withSchemeIdealBoundary_ideal (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).ideal = J := rfl

theorem withSchemeIdealBoundary_boundary (T : MarkedIdealWithBoundary.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).boundary = E := rfl

def withBoundary (T : MarkedIdealWithBoundary.{u}) (E : List T.scheme.IdealSheafData) :
    MarkedIdealWithBoundary.{u} where
  base := T.base
  instField := T.instField
  scheme := T.scheme
  objSpec := T.objSpec
  ideal := T.ideal
  mult := T.mult
  boundary := E

@[simp] theorem withBoundary_baseField (T : MarkedIdealWithBoundary.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).base = T.base := rfl

@[simp] theorem withBoundary_scheme (T : MarkedIdealWithBoundary.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).scheme = T.scheme := rfl

@[simp] theorem withBoundary_structureMorphism (T : MarkedIdealWithBoundary.{u})
    (E : List T.scheme.IdealSheafData) : (T.withBoundary E).objSpec = T.objSpec := rfl

@[simp] theorem withBoundary_ideal (T : MarkedIdealWithBoundary.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).ideal = T.ideal := rfl

@[simp] theorem withBoundary_mult (T : MarkedIdealWithBoundary.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).mult = T.mult := rfl

@[simp] theorem withBoundary_boundary (T : MarkedIdealWithBoundary.{u})
    (E : List T.scheme.IdealSheafData) : (T.withBoundary E).boundary = E := rfl

@[simp] theorem withBoundary_dim (T : MarkedIdealWithBoundary.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).dim = T.dim := rfl

@[simp] theorem withBoundary_self (T : MarkedIdealWithBoundary.{u}) :
    T.withBoundary T.boundary = T := rfl

def nontrivialPart {X : Scheme.{u}} (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => !(@decide (D = ⊤) (Classical.propDecidable _)))

def SameNontrivialBoundary {X : Scheme.{u}} (E E' : List X.IdealSheafData) : Prop :=
  nontrivialPart E = nontrivialPart E'

theorem sameNontrivialBoundary_iff {X : Scheme.{u}} (E E' : List X.IdealSheafData) :
    SameNontrivialBoundary E E' ↔ nontrivialPart E = nontrivialPart E' := Iff.rfl

theorem SameNontrivialBoundary.reflImpl {X : Scheme.{u}} (E : List X.IdealSheafData) :
    SameNontrivialBoundary E E := rfl

theorem SameNontrivialBoundary.symm {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : SameNontrivialBoundary E E') : SameNontrivialBoundary E' E := Eq.symm h

theorem SameNontrivialBoundary.trans {X : Scheme.{u}} {E E' E'' : List X.IdealSheafData}
    (h : SameNontrivialBoundary E E') (h' : SameNontrivialBoundary E' E'') : SameNontrivialBoundary E E'' := Eq.trans h h'

theorem nontrivialPart_append {X : Scheme.{u}} (A B : List X.IdealSheafData) :
    nontrivialPart (A ++ B) = nontrivialPart A ++ nontrivialPart B := by
  simp [nontrivialPart, List.filter_append]

theorem SameNontrivialBoundary.appendImpl_2 {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : List X.IdealSheafData}
    (h₁ : SameNontrivialBoundary L₁ L₁') (h₂ : SameNontrivialBoundary L₂ L₂') :
    SameNontrivialBoundary (L₁ ++ L₂) (L₁' ++ L₂') := by
  have e₁ : nontrivialPart L₁ = nontrivialPart L₁' := h₁
  have e₂ : nontrivialPart L₂ = nontrivialPart L₂' := h₂
  show nontrivialPart (L₁ ++ L₂) = nontrivialPart (L₁' ++ L₂')
  rw [nontrivialPart_append, nontrivialPart_append, e₁, e₂]

private theorem nontrivialPart_map_nontrivialPart {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (L : List X.IdealSheafData) :
    nontrivialPart ((nontrivialPart L).map f) = nontrivialPart (L.map f) := by
  have hcons_top : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, a = ⊤ →
      ∀ M : List Z.IdealSheafData, nontrivialPart (a :: M) = nontrivialPart M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = true := by simp [ha]
    simp [nontrivialPart, hb]
  have hcons_ne : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, ¬ a = ⊤ →
      ∀ M : List Z.IdealSheafData, nontrivialPart (a :: M) = a :: nontrivialPart M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = false := by simp [ha]
    simp [nontrivialPart, hb]
  induction L with
  | nil => simp [nontrivialPart]
  | cons a L ih =>
    by_cases ha : a = ⊤
    · have hfaImpl : f a = ⊤ := by rw [ha]; exact hf
      rw [hcons_top ha L, List.map_cons, hcons_top hfaImpl (L.map f), ih]
    · by_cases hfaImpl : f a = ⊤
      · rw [hcons_ne ha L, List.map_cons, List.map_cons,
          hcons_top hfaImpl ((nontrivialPart L).map f), hcons_top hfaImpl (L.map f), ih]
      · rw [hcons_ne ha L, List.map_cons, List.map_cons,
          hcons_ne hfaImpl ((nontrivialPart L).map f), hcons_ne hfaImpl (L.map f), ih]

theorem SameNontrivialBoundary.map {X Y : Scheme.{u}} (f : X.IdealSheafData → Y.IdealSheafData)
    (hf : f ⊤ = ⊤) {L L' : List X.IdealSheafData} (h : SameNontrivialBoundary L L') :
    SameNontrivialBoundary (L.map f) (L'.map f) := by
  have e : nontrivialPart L = nontrivialPart L' := h
  show nontrivialPart (L.map f) = nontrivialPart (L'.map f)
  rw [← nontrivialPart_map_nontrivialPart f hf L, ← nontrivialPart_map_nontrivialPart f hf L', e]

def AdmissibleUnderBoundaryReplacement : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}) (E' : List T.scheme.IdealSheafData), T.IsAdmissibleImpl →
    SameNontrivialBoundary T.boundary E' → (T.withBoundary E').IsAdmissibleImpl

def IsOrderBoundedByMult (T : MarkedIdealWithBoundary.{u}) : Prop :=
  ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)

theorem isOrderBoundedByMult_iff (T : MarkedIdealWithBoundary.{u}) :
    T.IsOrderBoundedByMult ↔ ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) := Iff.rfl

def IsBalancedImpl (T : MarkedIdealWithBoundary.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec) : Prop :=
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hft
  haveI : IsNoetherianRing T.base := inferInstance
  IsDerivBalanced T.base T.objSpec T.ideal T.mult

end MarkedIdealWithBoundary

namespace MarkedSequenceOfBlowups

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def boundaryLocus (s : MarkedSequenceOfBlowups p I m E) (t : ℕ) : Set ↥(s.toSequenceOfBlowups.schemeAt t) :=
  ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toSequenceOfBlowups.schemeAt t)))

theorem mem_boundaryLocus_iff (s : MarkedSequenceOfBlowups p I m E) (t : ℕ)
    (x : ↥(s.toSequenceOfBlowups.schemeAt t)) :
    x ∈ s.boundaryLocus t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.toSequenceOfBlowups.schemeAt t))) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toSequenceOfBlowups.schemeAt t))) := hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toSequenceOfBlowups.schemeAt t))) :=
      Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
    exact hx'

theorem boundaryLocusIffBoundary (s : MarkedSequenceOfBlowups p I m E) (t : ℕ)
    (x : ↥(s.toSequenceOfBlowups.schemeAt t)) :
    x ∈ s.boundaryLocus t ↔
      ∃ i : Fin (s.boundary t).length,
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toSequenceOfBlowups.schemeAt t)) := by
  rw [mem_boundaryLocus_iff]
  constructor
  · rintro ⟨D, hD, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
    refine ⟨i, ?_⟩
    rw [hi]
    exact hx
  · rintro ⟨i, hx⟩
    refine ⟨(s.boundary t).get i, ?_, hx⟩
    rw [List.get_eq_getElem]
    exact List.getElem_mem i.2

def otherBoundaryLocus (s : MarkedSequenceOfBlowups p I m E) (j t : ℕ) :
    Set ↥(s.toSequenceOfBlowups.schemeAt t) :=
  ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
    (((s.boundary t).get i).support : Set ↥(s.toSequenceOfBlowups.schemeAt t))

theorem mem_otherBoundaryLocus_iff (s : MarkedSequenceOfBlowups p I m E) (j t : ℕ)
    (x : ↥(s.toSequenceOfBlowups.schemeAt t)) :
    x ∈ s.otherBoundaryLocus j t ↔
      ∃ i : Fin (s.boundary t).length, (i : ℕ) ≠ j ∧
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toSequenceOfBlowups.schemeAt t)) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toSequenceOfBlowups.schemeAt t)) := hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toSequenceOfBlowups.schemeAt t)) :=
      Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    exact hx'

theorem otherBoundaryLocusSubsetBoundary (s : MarkedSequenceOfBlowups p I m E) (j t : ℕ) :
    s.otherBoundaryLocus j t ⊆ s.boundaryLocus t := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := (mem_otherBoundaryLocus_iff s j t x).mp hx
  exact (boundaryLocusIffBoundary s t x).mpr ⟨i, hxi⟩

end MarkedSequenceOfBlowups

structure IsMaxOrderReduction (P : ℕ → Prop) (A B : PrincipalizationAssignment.{u}) : Prop where
  cert : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    ∀ i, i < (A T).toSequenceOfBlowups.length →
      PrincipalizationCertificate ((A T).toSequenceOfBlowups.schemeAt i) ((A T).projectionToSpec i) ((A T).ideal i) T.mult
        ((A T).boundaryLocus i) ((A T).toSequenceOfBlowups.center i)
  orderRed_equiv : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    T.boundary = [] → T.IsOrderBoundedByMult →
    (A T).toSequenceOfBlowups.IsomorphicImpl_2 (B T).toSequenceOfBlowups
  base_change : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
      ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl →
      P ((T.baseChangeImpl L f).withBoundary E').dim →
      IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
        (A ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups (A T).toSequenceOfBlowups
  base_change_strict : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
      ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl →
      P ((T.baseChangeImpl L f).withBoundary E').dim →
      IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
        (A ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups (A T).toSequenceOfBlowups
  center_nonempty : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    ∀ i, i < (A T).toSequenceOfBlowups.length →
      (((A T).toSequenceOfBlowups.center i).support : Set ↥((A T).toSequenceOfBlowups.schemeAt i)).Nonempty
  resolvesImpl : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → (A T).IsResolution
  smooth_pullback : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      IsPullbackBlowupSequence h (A ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
        (A T).toSequenceOfBlowups
  smooth_pullback_strict : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.objSpec = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      IsStrictPullbackBlowupSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
        (A T).toSequenceOfBlowups
  trivial_of_coSupport_empty : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    orderAtLeastLocus T.ideal T.mult = ∅ → (A T).toSequenceOfBlowups.length = 0

theorem isMaxOrderReduction_of_forall_not (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : PrincipalizationAssignment.{u}) : IsMaxOrderReduction P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem IsMaxOrderReduction.mono {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsMaxOrderReduction P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsMaxOrderReduction Q A B := by
  constructor
  · intro T hV hQ
    exact hs.cert T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.orderRed_equiv T hV (hQP _ hQ)
  · intro T hV hQ L _ _ f E' hBEImpl hV' hQ'
    exact hs.base_change T hV (hQP _ hQ) L f E' hBEImpl hV' (hQP _ hQ')
  · intro T hV hQ L _ _ f E' hBEImpl hV' hQ'
    exact hs.base_change_strict T hV (hQP _ hQ) L f E' hBEImpl hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.center_nonempty T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.resolvesImpl T hV (hQP _ hQ)
  · intro T hV hQ Y q h _ hq E' hBEImpl hV' hQ'
    exact hs.smooth_pullback T hV (hQP _ hQ) Y q h hq E' hBEImpl hV' (hQP _ hQ')
  · intro T hV hQ Y q h _ _ hq E' hBEImpl hV' hQ'
    exact hs.smooth_pullback_strict T hV (hQP _ hQ) Y q h hq E' hBEImpl hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.trivial_of_coSupport_empty T hV (hQP _ hQ)

theorem IsMaxOrderReduction.isPullbackBlowupSequence_of_smooth {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsMaxOrderReduction P A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.objSpec = q)
    (hV' : (T.pullbackAlong Y q h).IsAdmissibleImpl) (hP' : P (T.pullbackAlong Y q h).dim) :
    IsPullbackBlowupSequence h (A (T.pullbackAlong Y q h)).toSequenceOfBlowups (A T).toSequenceOfBlowups :=
  hs.smooth_pullback T hV hP Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) hV' hP'

theorem IsMaxOrderReduction.isStrictPullbackBlowupSeq_of_smooth_surjective {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsMaxOrderReduction P A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.objSpec = q)
    (hV' : (T.pullbackAlong Y q h).IsAdmissibleImpl) (hP' : P (T.pullbackAlong Y q h).dim) :
    IsStrictPullbackBlowupSeq h (A (T.pullbackAlong Y q h)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.smooth_pullback_strict T hV hP Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) hV' hP'

theorem IsMaxOrderReduction.isPullbackBlowupSequencePullback {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsMaxOrderReduction P A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChangeImpl L f).IsAdmissibleImpl) (hP' : P (T.baseChangeImpl L f).dim) :
    IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (A (T.baseChangeImpl L f)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.base_change T hV hP L f (T.baseChangeImpl L f).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) hV' hP'

theorem IsMaxOrderReduction.isStrictPullbackBlowupSeq_baseChange {P : ℕ → Prop}
    {A B : PrincipalizationAssignment.{u}} (hs : IsMaxOrderReduction P A B) (T : MarkedIdealWithBoundary.{u})
    (hV : T.IsAdmissibleImpl) (hP : P T.dim) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChangeImpl L f).IsAdmissibleImpl) (hP' : P (T.baseChangeImpl L f).dim) :
    IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (A (T.baseChangeImpl L f)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.base_change_strict T hV hP L f (T.baseChangeImpl L f).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) hV' hP'

structure IsMaxOrderReductionData (P : ℕ → Prop) (A B : PrincipalizationAssignment.{u}) : Prop
    extends IsMaxOrderReduction P A B where
  markedIdealWithBoundaryIs_4 : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    orderAtLeastLocus ((A T).ideal (A T).toSequenceOfBlowups.length) T.mult = ∅
  markedIdealWithBoundaryIs_3 : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim →
    ∀ t, t < (A T).toSequenceOfBlowups.length →
      ∃ J : ((A T).toSequenceOfBlowups.schemeAt t).IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥((A T).toSequenceOfBlowups.schemeAt t), x ∉ (A T).boundaryLocus t →
          ∃ V : ((A T).toSequenceOfBlowups.schemeAt t).Opens, x ∈ V ∧
            J.comap V.ι = ((A T).ideal t).comap V.ι) ∧
        PrincipalizationCertificate ((A T).toSequenceOfBlowups.schemeAt t) ((A T).projectionToSpec t) J T.mult
          ((A T).boundaryLocus t) ((A T).toSequenceOfBlowups.center t)

theorem isMaxOrderReductionOfForallNot (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : PrincipalizationAssignment.{u}) : IsMaxOrderReductionData P A B :=
  ⟨isMaxOrderReduction_of_forall_not P hP A B,
    fun T _ hd => absurd hd (hP T.dim),
    fun T _ hd => absurd hd (hP T.dim)⟩

theorem IsMaxOrderReductionData.mono {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsMaxOrderReductionData P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsMaxOrderReductionData Q A B :=
  ⟨hs.toIsMaxOrderReduction.mono Q hQP,
    fun T hV hQ => hs.markedIdealWithBoundaryIs_4 T hV (hQP _ hQ),
    fun T hV hQ => hs.markedIdealWithBoundaryIs_3 T hV (hQP _ hQ)⟩

structure IsOrderReduction (P : ℕ → Prop) (A B : PrincipalizationAssignment.{u}) : Prop where
  cert : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    ∀ i, i < (A T).toSequenceOfBlowups.length →
      OrderCertificate ((A T).toSequenceOfBlowups.schemeAt i) ((A T).projectionToSpec i) ((A T).ideal i) T.mult
        ((A T).boundaryLocus i) ((A T).toSequenceOfBlowups.center i)
  base_change : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
      ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl →
      P ((T.baseChangeImpl L f).withBoundary E').dim →
      ((T.baseChangeImpl L f).withBoundary E').IsOrderBoundedByMult →
      IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
        (A ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups (A T).toSequenceOfBlowups
  base_change_strict : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
      ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl →
      P ((T.baseChangeImpl L f).withBoundary E').dim →
      ((T.baseChangeImpl L f).withBoundary E').IsOrderBoundedByMult →
      IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
        (A ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups (A T).toSequenceOfBlowups
  pushforward : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.objSpec = q →
      IsSmoothDivisor T.objSpec (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).IsAdmissibleImpl →
      (T.subst Y q J ([] : List Y.IdealSheafData)).dim < T.dim →
      T.ideal = imageIdealSheaf e J →
      IsPushforwardBlowupSeq e (B (T.subst Y q J ([] : List Y.IdealSheafData))).toSequenceOfBlowups
        (A T).toSequenceOfBlowups
  order_le : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    ∀ i, i ≤ (A T).toSequenceOfBlowups.length →
      ∀ x : ↥((A T).toSequenceOfBlowups.schemeAt i), orderAt ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    ∀ i, i < (A T).toSequenceOfBlowups.length →
      (((A T).toSequenceOfBlowups.center i).support : Set ↥((A T).toSequenceOfBlowups.schemeAt i)).Nonempty
  resolvesImpl : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult → (A T).IsResolution
  smooth_pullback : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult →
      IsPullbackBlowupSequence h (A ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
        (A T).toSequenceOfBlowups
  smooth_pullback_strict : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.objSpec = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult →
      IsStrictPullbackBlowupSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
        (A T).toSequenceOfBlowups
  trivial_of_coSupport_empty : ∀ T : MarkedIdealWithBoundary.{u}, T.IsAdmissibleImpl → P T.dim → T.IsOrderBoundedByMult →
    orderAtLeastLocus T.ideal T.mult = ∅ → (A T).toSequenceOfBlowups.length = 0

theorem isOrderReduction (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : PrincipalizationAssignment.{u}) : IsOrderReduction P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem IsOrderReduction.mono {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsOrderReduction P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsOrderReduction Q A B := by
  constructor
  · intro T hV hQ hO
    exact hs.cert T hV (hQP _ hQ) hO
  · intro T hV hQ hO L _ _ f E' hBEImpl hV' hQ' hO'
    exact hs.base_change T hV (hQP _ hQ) hO L f E' hBEImpl hV' (hQP _ hQ') hO'
  · intro T hV hQ hO L _ _ f E' hBEImpl hV' hQ' hO'
    exact hs.base_change_strict T hV (hQP _ hQ) hO L f E' hBEImpl hV' (hQP _ hQ') hO'
  · intro T hV hQ hO hb hm Y q e _ hq hsdImpl J hV' hdim hidImpl
    exact hs.pushforward T hV (hQP _ hQ) hO hb hm Y q e hq hsdImpl J hV' hdim hidImpl
  · intro T hV hQ hO
    exact hs.order_le T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.center_nonempty T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.resolvesImpl T hV (hQP _ hQ) hO
  · intro T hV hQ hO Y q h _ hq E' hBEImpl hV' hQ' hO'
    exact hs.smooth_pullback T hV (hQP _ hQ) hO Y q h hq E' hBEImpl hV' (hQP _ hQ') hO'
  · intro T hV hQ hO Y q h _ _ hq E' hBEImpl hV' hQ' hO'
    exact hs.smooth_pullback_strict T hV (hQP _ hQ) hO Y q h hq E' hBEImpl hV' (hQP _ hQ') hO'
  · intro T hV hQ hO
    exact hs.trivial_of_coSupport_empty T hV (hQP _ hQ) hO

theorem IsOrderReduction.isPullbackBlowupSequence_of_smooth {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsOrderReduction P A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (hO : T.IsOrderBoundedByMult) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] (hq : h ≫ T.objSpec = q)
    (hV' : (T.pullbackAlong Y q h).IsAdmissibleImpl) (hP' : P (T.pullbackAlong Y q h).dim)
    (hO' : (T.pullbackAlong Y q h).IsOrderBoundedByMult) :
    IsPullbackBlowupSequence h (A (T.pullbackAlong Y q h)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.smooth_pullback T hV hP hO Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) hV' hP' hO'

theorem IsOrderReduction.isStrictPullbackBlowupSeq_of_smooth_surjective {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsOrderReduction P A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (hO : T.IsOrderBoundedByMult) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.objSpec = q)
    (hV' : (T.pullbackAlong Y q h).IsAdmissibleImpl) (hP' : P (T.pullbackAlong Y q h).dim)
    (hO' : (T.pullbackAlong Y q h).IsOrderBoundedByMult) :
    IsStrictPullbackBlowupSeq h (A (T.pullbackAlong Y q h)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.smooth_pullback_strict T hV hP hO Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) hV' hP' hO'

theorem IsOrderReduction.isPullbackBlowupSequencePullback {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsOrderReduction P A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (hO : T.IsOrderBoundedByMult) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChangeImpl L f).IsAdmissibleImpl) (hP' : P (T.baseChangeImpl L f).dim)
    (hO' : (T.baseChangeImpl L f).IsOrderBoundedByMult) :
    IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (A (T.baseChangeImpl L f)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.base_change T hV hP hO L f (T.baseChangeImpl L f).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) hV' hP' hO'

theorem IsOrderReduction.isStrictPullbackBlowupSeq_baseChange {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsOrderReduction P A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (hO : T.IsOrderBoundedByMult) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChangeImpl L f).IsAdmissibleImpl) (hP' : P (T.baseChangeImpl L f).dim)
    (hO' : (T.baseChangeImpl L f).IsOrderBoundedByMult) :
    IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (A (T.baseChangeImpl L f)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.base_change_strict T hV hP hO L f (T.baseChangeImpl L f).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) hV' hP' hO'

structure IsBoundaryDivisorReduction (P : ℕ → Prop) (j : ℕ) (A B : PrincipalizationAssignment.{u}) : Prop where
  base_change : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim → T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
      E'.take (j + 1) = (T.baseChangeImpl L f).boundary.take (j + 1) →
    ∀ hV' : ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl,
      P ((T.baseChangeImpl L f).withBoundary E').dim →
      ((T.baseChangeImpl L f).withBoundary E').IsOrderBoundedByMult →
      ((T.baseChangeImpl L f).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType →
      j < ((T.baseChangeImpl L f).withBoundary E').boundary.length →
      IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
        (A ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups (A T).toSequenceOfBlowups
  base_change_strict : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim → T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChangeImpl L f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl L f).boundary E' →
      E'.take (j + 1) = (T.baseChangeImpl L f).boundary.take (j + 1) →
    ∀ hV' : ((T.baseChangeImpl L f).withBoundary E').IsAdmissibleImpl,
      P ((T.baseChangeImpl L f).withBoundary E').dim →
      ((T.baseChangeImpl L f).withBoundary E').IsOrderBoundedByMult →
      ((T.baseChangeImpl L f).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType →
      j < ((T.baseChangeImpl L f).withBoundary E').boundary.length →
      IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
        (A ((T.baseChangeImpl L f).withBoundary E')).toSequenceOfBlowups (A T).toSequenceOfBlowups
  order_le : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim → T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ i, i ≤ (A T).toSequenceOfBlowups.length →
      ∀ x : ↥((A T).toSequenceOfBlowups.schemeAt i), orderAt ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim → T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ i, i < (A T).toSequenceOfBlowups.length →
      (((A T).toSequenceOfBlowups.center i).support : Set ↥((A T).toSequenceOfBlowups.schemeAt i)).Nonempty
  pushforward : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim → T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length, T.mult = 1 →
    ∀ J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData,
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.objSpec) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).IsAdmissibleImpl →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.objSpec) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).dim < T.dim →
      T.ideal = imageIdealSheaf (T.boundary.get ⟨j, hj⟩).subschemeι J →
      IsPushforwardBlowupSeq (T.boundary.get ⟨j, hj⟩).subschemeι
        (B (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.objSpec) J
            ((T.boundary.eraseIdx j).map
              (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)))).toSequenceOfBlowups
        (A T).toSequenceOfBlowups
  shape : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim → T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length,
    ∃ (D : ∀ t : ℕ, ((A T).toSequenceOfBlowups.schemeAt t).IdealSheafData) (b : Bool),
      (∀ t ≤ (A T).toSequenceOfBlowups.length, IsSmoothDivisor ((A T).projectionToSpec t) (D t)) ∧
      D 0 = (T.boundary.get ⟨j, hj⟩).comap (A T).toSequenceOfBlowups.isoZero.hom ∧
      (∀ t < (A T).toSequenceOfBlowups.length,
        (((A T).toSequenceOfBlowups.center t).support : Set ↥((A T).toSequenceOfBlowups.schemeAt t)) ⊆
          (((D t).support : Set ↥((A T).toSequenceOfBlowups.schemeAt t)))) ∧
      (b = true →
        0 < (A T).toSequenceOfBlowups.length ∧
        IsOpen ((D 0).subschemeι.base ⁻¹'
          ((((A T).toSequenceOfBlowups.center 0).support : Set ↥((A T).toSequenceOfBlowups.schemeAt 0)))) ∧
        D 1 = (D 0).comap ((A T).toSequenceOfBlowups.transitionMapSucc 0)) ∧
      (∀ t < (A T).toSequenceOfBlowups.length, ¬ (b = true ∧ t = 0) →
        D (t + 1) = strictTransform ((A T).toSequenceOfBlowups.transitionMapSucc t)
          ((A T).toSequenceOfBlowups.center t) (D t)) ∧
      (orderAtLeastLocus (A T).lastIdeal T.mult ∩
        (((D (A T).toSequenceOfBlowups.length).support :
          Set ↥((A T).toSequenceOfBlowups.schemeAt (A T).toSequenceOfBlowups.length)))) = ∅ ∧
      (∀ t < (A T).toSequenceOfBlowups.length, ¬ (b = true ∧ t = 0) →
        ∃ J : (D t).subscheme.IdealSheafData,
          NonzeroOnComponents J ∧
          (∀ x : ↥(D t).subscheme,
            (D t).subschemeι.base x ∉ (A T).otherBoundaryLocus j t →
            ∃ V : (D t).subscheme.Opens, x ∈ V ∧
              J.comap V.ι = (((A T).ideal t).comap (D t).subschemeι).comap V.ι) ∧
          PrincipalizationCertificate (D t).subscheme ((D t).subschemeι ≫ (A T).projectionToSpec t) J T.mult
            ((D t).subschemeι.base ⁻¹' (A T).otherBoundaryLocus j t)
            (((A T).toSequenceOfBlowups.center t).comap (D t).subschemeι))
  smooth_pullback : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim → T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
      E'.take (j + 1) = (T.pullbackAlong Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl,
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult →
      ((T.pullbackAlong Y q h).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType →
      j < ((T.pullbackAlong Y q h).withBoundary E').boundary.length →
      IsPullbackBlowupSequence h (A ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
        (A T).toSequenceOfBlowups
  smooth_pullback_strict : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim → T.IsOrderBoundedByMult →
    T.IsBalancedImpl hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.objSpec = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E' →
      E'.take (j + 1) = (T.pullbackAlong Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl,
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult →
      ((T.pullbackAlong Y q h).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType →
      j < ((T.pullbackAlong Y q h).withBoundary E').boundary.length →
      IsStrictPullbackBlowupSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
        (A T).toSequenceOfBlowups
  trivial_of_coSupport_empty : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), P T.dim →
    T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType → j < T.boundary.length →
    orderAtLeastLocus T.ideal T.mult = ∅ → (A T).toSequenceOfBlowups.length = 0

theorem isBoundaryDivisorReduction (P : ℕ → Prop) (hP : ∀ n, ¬ P n) (j : ℕ)
    (A B : PrincipalizationAssignment.{u}) : IsBoundaryDivisorReduction P j A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem IsBoundaryDivisorReduction.mono {P : ℕ → Prop} {j : ℕ} {A B : PrincipalizationAssignment.{u}}
    (hs : IsBoundaryDivisorReduction P j A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsBoundaryDivisorReduction Q j A B := by
  constructor
  · intro T hV hQ hO hD hj L _ _ f E' hBEImpl hVHQ hV' hQ' hO' hD' hj'
    exact hs.base_change T hV (hQP _ hQ) hO hD hj L f E' hBEImpl hVHQ hV' (hQP _ hQ') hO' hD' hj'
  · intro T hV hQ hO hD hj L _ _ f E' hBEImpl hVHQ hV' hQ' hO' hD' hj'
    exact hs.base_change_strict T hV (hQP _ hQ) hO hD hj L f E' hBEImpl hVHQ hV' (hQP _ hQ') hO'
      hD' hj'
  · intro T hV hQ hO hD hj
    exact hs.order_le T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj
    exact hs.center_nonempty T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj hm J hV' hdim hidImpl
    exact hs.pushforward T hV (hQP _ hQ) hO hD hj hm J hV' hdim hidImpl
  · intro T hV hQ hO hD hj
    exact hs.shape T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj Y q h _ hq E' hBEImpl hVHQ hV' hQ' hO' hD' hj'
    exact hs.smooth_pullback T hV (hQP _ hQ) hO hD hj Y q h hq E' hBEImpl hVHQ hV' (hQP _ hQ')
      hO' hD' hj'
  · intro T hV hQ hO hD hj Y q h _ _ hq E' hBEImpl hVHQ hV' hQ' hO' hD' hj'
    exact hs.smooth_pullback_strict T hV (hQP _ hQ) hO hD hj Y q h hq E' hBEImpl hVHQ hV'
      (hQP _ hQ') hO' hD' hj'
  · intro T hV hQ hO hD hj hcs
    exact hs.trivial_of_coSupport_empty T hV (hQP _ hQ) hO hD hj hcs

theorem IsBoundaryDivisorReduction.isPullbackBlowupSequence_of_smooth {P : ℕ → Prop} {j : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hs : IsBoundaryDivisorReduction P j A B) (T : MarkedIdealWithBoundary.{u})
    (hV : T.IsAdmissibleImpl) (hP : P T.dim) (hO : T.IsOrderBoundedByMult)
    (hD : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.objSpec = q)
    (hV' : (T.pullbackAlong Y q h).IsAdmissibleImpl) (hP' : P (T.pullbackAlong Y q h).dim)
    (hO' : (T.pullbackAlong Y q h).IsOrderBoundedByMult)
    (hD' : (T.pullbackAlong Y q h).IsBalancedImpl hV'.locallyOfFiniteType)
    (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    IsPullbackBlowupSequence h (A (T.pullbackAlong Y q h)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.smooth_pullback T hV hP hO hD hj Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) rfl hV' hP' hO' hD' hj'

theorem IsBoundaryDivisorReduction.isStrictPullbackBlowupSeq_of_smooth_surjective {P : ℕ → Prop} {j : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hs : IsBoundaryDivisorReduction P j A B) (T : MarkedIdealWithBoundary.{u})
    (hV : T.IsAdmissibleImpl) (hP : P T.dim) (hO : T.IsOrderBoundedByMult)
    (hD : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.objSpec = q)
    (hV' : (T.pullbackAlong Y q h).IsAdmissibleImpl) (hP' : P (T.pullbackAlong Y q h).dim)
    (hO' : (T.pullbackAlong Y q h).IsOrderBoundedByMult)
    (hD' : (T.pullbackAlong Y q h).IsBalancedImpl hV'.locallyOfFiniteType)
    (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    IsStrictPullbackBlowupSeq h (A (T.pullbackAlong Y q h)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.smooth_pullback_strict T hV hP hO hD hj Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) rfl hV' hP' hO' hD' hj'

theorem IsBoundaryDivisorReduction.isPullbackBlowupSequencePullback {P : ℕ → Prop} {j : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hs : IsBoundaryDivisorReduction P j A B) (T : MarkedIdealWithBoundary.{u})
    (hV : T.IsAdmissibleImpl) (hP : P T.dim) (hO : T.IsOrderBoundedByMult)
    (hD : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChangeImpl L f).IsAdmissibleImpl) (hP' : P (T.baseChangeImpl L f).dim)
    (hO' : (T.baseChangeImpl L f).IsOrderBoundedByMult)
    (hD' : (T.baseChangeImpl L f).IsBalancedImpl hV'.locallyOfFiniteType)
    (hj' : j < (T.baseChangeImpl L f).boundary.length) :
    IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (A (T.baseChangeImpl L f)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.base_change T hV hP hO hD hj L f (T.baseChangeImpl L f).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) rfl hV' hP' hO' hD' hj'

theorem IsBoundaryDivisorReduction.isStrictPullbackBlowupSeq_baseChange {P : ℕ → Prop} {j : ℕ}
    {A B : PrincipalizationAssignment.{u}} (hs : IsBoundaryDivisorReduction P j A B) (T : MarkedIdealWithBoundary.{u})
    (hV : T.IsAdmissibleImpl) (hP : P T.dim) (hO : T.IsOrderBoundedByMult)
    (hD : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChangeImpl L f).IsAdmissibleImpl) (hP' : P (T.baseChangeImpl L f).dim)
    (hO' : (T.baseChangeImpl L f).IsOrderBoundedByMult)
    (hD' : (T.baseChangeImpl L f).IsBalancedImpl hV'.locallyOfFiniteType)
    (hj' : j < (T.baseChangeImpl L f).boundary.length) :
    IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base L f))
      (A (T.baseChangeImpl L f)).toSequenceOfBlowups (A T).toSequenceOfBlowups := by
  exact hs.base_change_strict T hV hP hO hD hj L f (T.baseChangeImpl L f).boundary
    (MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl _) rfl hV' hP' hO' hD' hj'

structure IsBoundaryPositionInvariant (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u}) : Prop where
  shift : ∀ (T : MarkedIdealWithBoundary.{u}), P T.dim → T.IsOrderBoundedByMult →
    ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec, T.IsBalancedImpl hft →
    ∀ (E₁ E₂ E₁' E₂' : List T.scheme.IdealSheafData) (D : T.scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary E₁ E₁' → MarkedIdealWithBoundary.SameNontrivialBoundary E₂ E₂' →
      (T.withBoundary (E₁ ++ D :: E₂)).IsAdmissibleImpl →
      (T.withBoundary (E₁' ++ D :: E₂')).IsAdmissibleImpl →
      ((A E₁.length) (T.withBoundary (E₁ ++ D :: E₂))).toSequenceOfBlowups.IsomorphicImpl_2
        ((A E₁'.length) (T.withBoundary (E₁' ++ D :: E₂'))).toSequenceOfBlowups

theorem isBoundaryPositionInvariant (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A : ℕ → PrincipalizationAssignment.{u}) : IsBoundaryPositionInvariant P A := by
  constructor
  exact fun T hd => absurd hd (hP T.dim)

theorem IsBoundaryPositionInvariant.mono {P : ℕ → Prop} {A : ℕ → PrincipalizationAssignment.{u}}
    (hs : IsBoundaryPositionInvariant P A) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsBoundaryPositionInvariant Q A := by
  refine ⟨?_⟩
  intro T hNatDegreeLeN_2 hO hft hD E₁ E₂ E₁' E₂' D hBE1 hBE2 hV hV'
  exact hs.shift T (hQP _ hNatDegreeLeN_2) hO hft hD E₁ E₂ E₁' E₂' D hBE1 hBE2 hV hV'

def SpecCommRingCatCondition_3 (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∃ q : W ⟶ Spec (CommRingCat.of k), PrincipalizationCertificate W q I m Mem Z

theorem memIffSpec (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData)
    (m : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData) :
    SpecCommRingCatCondition_3 k W I m Mem Z ↔
      ∃ q : W ⟶ Spec (CommRingCat.of k), PrincipalizationCertificate W q I m Mem Z := Iff.rfl

theorem memInProof_5 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : PrincipalizationCertificate W q I m Mem Z) : SpecCommRingCatCondition_3 k W I m Mem Z :=
  ⟨q, h⟩

theorem memInProof_6 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    SpecCommRingCatCondition_3 k W I m Mem Z :=
  ⟨q, PrincipalizationCertificate.memoryImpl h⟩

theorem memInProof_3 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) : SpecCommRingCatCondition_3 k W I m Mem Z :=
  ⟨q, PrincipalizationCertificate.largeImpl hm⟩

theorem memInProof_4 {k : Type u} [Field k] {W : Scheme.{u}}
    {I : W.IdealSheafData} {m : ℕ} {Mem Mem' : Set ↥W} {Z : W.IdealSheafData}
    (h : SpecCommRingCatCondition_3 k W I m Mem Z) (hsub : Mem ⊆ Mem') : SpecCommRingCatCondition_3 k W I m Mem' Z := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, principalizationCertificate_mono_of_subset hsub hq⟩

theorem IsMaxOrderReduction.baseSchemeAt {P : ℕ → Prop} {A B : PrincipalizationAssignment.{u}}
    (hs : IsMaxOrderReduction P A B) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : P T.dim)
    (t : ℕ) (ht : t < (A T).toSequenceOfBlowups.length) :
    SpecCommRingCatCondition_3 T.base ((A T).toSequenceOfBlowups.schemeAt t) ((A T).ideal t) T.mult
      ((A T).boundaryLocus t) ((A T).toSequenceOfBlowups.center t) :=
  ⟨(A T).projectionToSpec t, hs.cert T hV hP t ht⟩

end FunctorialResolution
