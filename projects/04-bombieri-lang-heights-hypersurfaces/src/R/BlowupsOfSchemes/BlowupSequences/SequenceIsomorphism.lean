import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.StrongResolution
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

private theorem mem_specMap_asIdeal {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    (q : PrimeSpectrum B) (a : A) :
    a ∈ ((Spec.map ψ) q).asIdeal ↔ (ConcreteCategory.hom ψ) a ∈ q.asIdeal := Iff.rfl

private theorem vanishingIdeal_preimage_specMap {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ]
    (W : Set (PrimeSpectrum A)) :
    PrimeSpectrum.vanishingIdeal (⇑(Spec.map φ) ⁻¹' W)
      = Ideal.map (ConcreteCategory.hom φ) (PrimeSpectrum.vanishingIdeal W) := by
  have hinv : ∀ p : PrimeSpectrum (A : Type u),
      ((Spec.map φ) ((Spec.map (inv φ)) p) : PrimeSpectrum (A : Type u)) = p := by
    intro p
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    constructor
    · intro hmem
      have h1 : (ConcreteCategory.hom (inv φ)) ((ConcreteCategory.hom φ) a) ∈ p.asIdeal :=
        (mem_specMap_asIdeal (inv φ) p _).mp ((mem_specMap_asIdeal φ _ a).mp hmem)
      rwa [IsIso.hom_inv_id_apply] at h1
    · intro hmem
      refine (mem_specMap_asIdeal φ _ a).mpr ?_
      refine (mem_specMap_asIdeal (inv φ) p _).mpr ?_
      rw [IsIso.hom_inv_id_apply]
      exact hmem
  apply le_antisymm
  · intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    have hmem : (ConcreteCategory.hom (inv φ)) a ∈ PrimeSpectrum.vanishingIdeal W := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      have h1 : (Spec.map φ) ((Spec.map (inv φ)) p) ∈ W :=
        cast (congrArg (fun x : PrimeSpectrum (A : Type u) => x ∈ W) (hinv p)).symm hp
      exact (mem_specMap_asIdeal (inv φ) p a).mp (ha _ h1)
    have h3 : (ConcreteCategory.hom φ) ((ConcreteCategory.hom (inv φ)) a) = a := by
      rw [IsIso.inv_hom_id_apply]
    have h5 := Ideal.mem_map_of_mem (ConcreteCategory.hom φ) hmem
    rwa [h3] at h5
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal]
    intro q hq
    exact (mem_specMap_asIdeal φ q a).mp (ha _ hq)

private theorem vanishingIdeal_preimage_fromSpec_of_isIso {Y Y' : Scheme.{u}} (ψ : Y' ⟶ Y) [IsIso ψ]
    (T : Set Y) (U : Y.affineOpens) (hV : IsAffineOpen (ψ ⁻¹ᵁ (U : Y.Opens))) :
    PrimeSpectrum.vanishingIdeal (⇑hV.fromSpec ⁻¹' (⇑ψ ⁻¹' T))
      = Ideal.map (ConcreteCategory.hom (ψ.app (U : Y.Opens)))
          (PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' T)) := by
  have : IsIso (ψ.app (U : Y.Opens)) := inferInstance
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have happ : ψ.appLE (U : Y.Opens) (ψ ⁻¹ᵁ (U : Y.Opens)) le_rfl = ψ.app (U : Y.Opens) := by
    simp [Scheme.Hom.appLE]
  have hsq : Spec.map (ψ.app (U : Y.Opens)) ≫ hU.fromSpec = hV.fromSpec ≫ ψ := by
    rw [← happ]
    exact AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec ψ hU hV le_rfl
  have hptImpl : ∀ z, ψ (hV.fromSpec z) = hU.fromSpec ((Spec.map (ψ.app (U : Y.Opens))) z) := by
    intro z
    have h := congrArg
      (fun m : Spec Γ(Y', ψ ⁻¹ᵁ (U : Y.Opens)) ⟶ Y => ⇑m z) hsq
    simpa using h.symm
  refine Eq.trans ?_ (vanishingIdeal_preimage_specMap (ψ.app (U : Y.Opens)) (⇑hU.fromSpec ⁻¹' T))
  exact congrArg PrimeSpectrum.vanishingIdeal
    (Set.ext fun z => iff_of_eq (congrArg (fun y => y ∈ T) (hptImpl z)))

private theorem map_mem_maximalIdeal_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {a : R}
    (h : a ∈ IsLocalRing.maximalIdeal R) : e a ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  intro hu
  exact h (by simpa using hu.map (e.symm : S →+* R))

private theorem isRegularParameterSystem_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : IsRegularParameterSystem R n x) :
    IsRegularParameterSystem S n (fun i => e (x i)) := by
  obtain ⟨hspanImpl, hdim⟩ := h
  have hle : Ideal.span (Set.range fun i => e (x i)) ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.span_le]
    rintro z ⟨i, rfl⟩
    show e (x i) ∈ IsLocalRing.maximalIdeal S
    refine map_mem_maximalIdeal_ringEquiv e ?_
    rw [← hspanImpl]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hgeImpl : IsLocalRing.maximalIdeal S ≤ Ideal.span (Set.range fun i => e (x i)) := by
    intro y hy
    have h1 : Ideal.span (Set.range x)
        ≤ Ideal.comap (e : R →+* S) (Ideal.span (Set.range fun i => e (x i))) := by
      rw [Ideal.span_le]
      rintro z ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h2 : e.symm y ∈ IsLocalRing.maximalIdeal R := map_mem_maximalIdeal_ringEquiv e.symm hy
    have h3 : e.symm y ∈ Ideal.span (Set.range x) := by rw [hspanImpl]; exact h2
    have h4 := h1 h3
    rw [Ideal.mem_comap] at h4
    simpa using h4
  exact ⟨le_antisymm hle hgeImpl, hdim.trans (ringKrullDim_eq_of_ringEquiv e)⟩

private theorem isRegularParameterSystem_congr {R : Type u} [CommRing R] [IsLocalRing R]
    (n : ℕ) {x y : Fin n → R} (h : ∀ i, x i = y i) (hy : IsRegularParameterSystem R n y) :
    IsRegularParameterSystem R n x := by
  have hxy : x = y := funext h
  rw [hxy]
  exact hy

private theorem iso_inv_comp_eq_comp_inv {W Y Z T : Scheme.{u}} (a : W ≅ Y) (b : Z ≅ T)
    (p : W ⟶ Z) (q : Y ⟶ T) (hw : a.hom ≫ q = p ≫ b.hom) :
    a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem eqToIso_hom_comp_projectionToBase_of_eq {X : Scheme.{u}} (s : SequenceOfBlowups X) {i j : ℕ}
    (hij : i = j) : (eqToIso (congrArg s.schemeAt hij)).hom ≫ s.objSpec j = s.objSpec i := by
  subst hij
  simp

private theorem sEqObjSpec {X : Scheme.{u}} {B B' : SequenceOfBlowups X}
    (e : ∀ i : ℕ, i ≤ B.length → (B.schemeAt i ≅ B'.schemeAt i))
    (h0 : (e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom)
    (hstepImpl : ∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.transitionMapSucc i = B.transitionMapSucc i ≫ (e i hi.le).hom) :
    ∀ (i : ℕ) (hi : i ≤ B.length), (e i hi).hom ≫ B'.objSpec i = B.objSpec i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [B'.projectionToBase_zero, B.projectionToBase_zero]
    exact h0
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    rw [B'.projectionToBase_succ, B.projectionToBase_succ, ← Category.assoc]
    show ((e (n + 1) hn).hom ≫ B'.transitionMapSucc n) ≫ B'.objSpec n
      = B.transitionMapSucc n ≫ B.objSpec n
    rw [hstepImpl n hn, Category.assoc, ih hn.le]

private theorem mem_support_of_mem_support_comap {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (I : Z.IdealSheafData) {x : Y} (hx : x ∈ (I.comap g).support) : g x ∈ I.support := by
  have h := Scheme.IdealSheafData.support_comap I g
  rw [h] at hx
  exact hx

private theorem inv_mem_support_comap_of_iso {Y Z : Scheme.{u}} (g : Y ≅ Z) (I : Z.IdealSheafData)
    {x : Z} (hx : x ∈ I.support) : g.inv x ∈ (I.comap g.hom).support := by
  have hI : (I.comap g.hom).comap g.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hx' : x ∈ ((I.comap g.hom).comap g.inv).support := by rw [hI]; exact hx
  exact mem_support_of_mem_support_comap g.inv (I.comap g.hom) hx'

private theorem isIso_restrict_of_eq {Y Z : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (U : Z.Opens) (h : IsIso (f₁ ∣_ U)) : IsIso (f₂ ∣_ U) := by
  subst hf
  exact h

private theorem isOpenMap_iso_hom {Y Z : Scheme.{u}} (g : Y ≅ Z) : IsOpenMap (⇑g.hom) :=
  (Scheme.homeoOfIso g).isOpenMap

private theorem isStrictNormalCrossingsDivisor_reducedInverseImage_iso_inv_comp {Y Y' X : Scheme.{u}} (g : Y ≅ Y') (p : Y ⟶ X)
    (S : TopologicalSpace.Closeds X) (hS : IsStrictNormalCrossingsDivisor (reducedInverseImage p S)) :
    IsStrictNormalCrossingsDivisor (reducedInverseImage (g.inv ≫ p) S) := by
  intro y'
  obtain ⟨hreg, U, hy, n, fs, J, hrsp, hideal_2⟩ := hS (g.inv.base y')
  have hsi : IsIso (g.inv.stalkMap y') := inferInstance
  have hV : IsAffineOpen (g.inv ⁻¹ᵁ (U : Y.Opens)) := U.2.preimage_of_isIso g.inv
  have he : ∀ t, (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv t
      = (ConcreteCategory.hom (g.inv.stalkMap y')) t := fun _ => rfl
  have hnatImpl : ∀ s : Γ(Y, (U : Y.Opens)),
      (ConcreteCategory.hom (Y'.presheaf.germ (g.inv ⁻¹ᵁ (U : Y.Opens)) y' hy))
          ((ConcreteCategory.hom (g.inv.app (U : Y.Opens))) s)
        = (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
            ((ConcreteCategory.hom (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) s) := by
    intro s
    rw [he]
    simp
  refine ⟨?_, ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩, hy, n,
    fun i => (ConcreteCategory.hom (g.inv.app (U : Y.Opens))) (fs i), J, ?_, ?_⟩
  · have := hreg
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
  · refine isRegularParameterSystem_congr n (fun i => hnatImpl (fs i)) ?_
    exact isRegularParameterSystem_ringEquiv
      (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv n
      (fun i => (ConcreteCategory.hom
        (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) (fs i)) hrsp
  · have h1 : (reducedInverseImage (g.inv ≫ p) S).ideal ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩
        = PrimeSpectrum.vanishingIdeal
            (⇑hV.fromSpec ⁻¹' (⇑(g.inv ≫ p) ⁻¹' (S : Set X))) := by
      simp [reducedInverseImage, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have h2 : (reducedInverseImage p S).ideal U
        = PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' (⇑p ⁻¹' (S : Set X))) := by
      simp [reducedInverseImage, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have hcomp : (⇑(g.inv ≫ p) ⁻¹' (S : Set X)) = ⇑g.inv ⁻¹' (⇑p ⁻¹' (S : Set X)) := by
      ext z
      simp
    rw [h1, hcomp, vanishingIdeal_preimage_fromSpec_of_isIso g.inv (⇑p ⁻¹' (S : Set X)) U hV, ← h2, hideal_2,
      Ideal.map_span]
    simp [map_prod]

theorem SequenceOfBlowups.IsomorphicImpl_2.symm {X : Scheme.{u}} {B B' : SequenceOfBlowups X}
    (h : B.IsomorphicImpl_2 B') : B'.IsomorphicImpl_2 B := by
  obtain ⟨hL, e, h0, hstepImpl, hcen⟩ := h
  have p1 : (e 0 (Nat.zero_le _)).inv ≫ B.isoZero.hom = B'.isoZero.hom := by
    rw [Iso.inv_comp_eq]
    exact h0.symm
  have p2 : ∀ (i : ℕ) (hi : i < B'.length),
      (e (i + 1) (by omega)).inv ≫ B.transitionMapSucc i
        = B'.transitionMapSucc i ≫ (e i (by omega)).inv := by
    intro i hi
    have hi' : i < B.length := by omega
    exact iso_inv_comp_eq_comp_inv (e (i + 1) hi') (e i hi'.le) (B.transitionMapSucc i)
      (B'.transitionMapSucc i) (hstepImpl i hi')
  have p3Impl : ∀ (i : ℕ) (hi : i < B'.length),
      (B.center i).comap (e i (by omega)).inv = B'.center i := by
    intro i hi
    have hi' : i < B.length := by omega
    rw [← hcen i hi', ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  exact ⟨hL.symm, fun i hi => (e i (by omega)).symm, p1, p2, p3Impl⟩

theorem SequenceOfBlowups.IsomorphicImpl_2.trans {X : Scheme.{u}} {B B' B'' : SequenceOfBlowups X}
    (h : B.IsomorphicImpl_2 B') (h' : B'.IsomorphicImpl_2 B'') : B.IsomorphicImpl_2 B'' := by
  obtain ⟨hL, e, h0, hstepImpl, hcen⟩ := h
  obtain ⟨hL', g, g0Impl, gstep, gcen⟩ := h'
  have p1 : ((e 0 (Nat.zero_le _)).hom ≫ (g 0 (Nat.zero_le _)).hom) ≫ B''.isoZero.hom
      = B.isoZero.hom := by
    rw [Category.assoc, g0Impl, h0]
  have p2 : ∀ (i : ℕ) (hi : i < B.length),
      ((e (i + 1) hi).hom ≫ (g (i + 1) (by omega)).hom) ≫ B''.transitionMapSucc i
        = B.transitionMapSucc i ≫ ((e i hi.le).hom ≫ (g i (by omega)).hom) := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Category.assoc, gstep i hi', ← Category.assoc, hstepImpl i hi, Category.assoc]
  have p3Impl : ∀ (i : ℕ) (hi : i < B.length),
      (B''.center i).comap ((e i hi.le).hom ≫ (g i (by omega)).hom) = B.center i := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Scheme.IdealSheafData.comap_comp, gcen i hi', hcen i hi]
  exact ⟨hL.trans hL', fun i hi => (e i hi) ≪≫ (g i (by omega)), p1, p2, p3Impl⟩

theorem SequenceOfBlowups.IsomorphicImpl_2.exists_lastObjIso {X : Scheme.{u}} {B B' : SequenceOfBlowups X}
    (h : B.IsomorphicImpl_2 B') :
    ∃ e : B.top ≅ B'.top, e.hom ≫ B'.lastMap = B.lastMap := by
  obtain ⟨hL, e, h0, hstepImpl, _⟩ := h
  refine ⟨e B.length le_rfl ≪≫ eqToIso (congrArg B'.schemeAt hL), ?_⟩
  rw [SequenceOfBlowups.lastStructMap_eq_projectionToBase, SequenceOfBlowups.lastStructMap_eq_projectionToBase, Iso.trans_hom,
    Category.assoc, eqToIso_hom_comp_projectionToBase_of_eq B' hL]
  exact sEqObjSpec e h0 hstepImpl B.length le_rfl

theorem IsStrongResolution.of_isomorphic (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    {B B' : SequenceOfBlowups X} (h : B.IsomorphicImpl_2 B') (hB : IsStrongResolution k X f B) :
    IsStrongResolution k X f B' := by
  obtain ⟨ε, hε⟩ := h.exists_lastObjIso
  obtain ⟨hs, hp, hiso, hd, hc, hsnc⟩ := hB
  have hmapImpl : B'.lastMap = ε.inv ≫ B.lastMap := by
    rw [← hε, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have q1Impl : AlgebraicGeometry.Smooth (B'.lastMap ≫ f) := by
    have := hs
    rw [hmapImpl, Category.assoc]
    infer_instance
  have q2Impl : AlgebraicGeometry.IsProper B'.lastMap := by
    have := hp
    rw [hmapImpl]
    infer_instance
  have q3Impl : CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict B'.lastMap f.smoothLocus) := by
    have hres : IsIso (ε.hom ∣_ (B'.lastMap ⁻¹ᵁ f.smoothLocus)) := inferInstance
    have hA : IsIso (ε.hom ∣_ (B'.lastMap ⁻¹ᵁ f.smoothLocus) ≫ B'.lastMap ∣_ f.smoothLocus) := by
      have h0 : IsIso ((ε.hom ≫ B'.lastMap) ∣_ f.smoothLocus) :=
        isIso_restrict_of_eq hε.symm f.smoothLocus hiso
      rw [AlgebraicGeometry.morphismRestrict_comp] at h0
      exact h0
    exact IsIso.of_isIso_comp_left (ε.hom ∣_ (B'.lastMap ⁻¹ᵁ f.smoothLocus))
      (B'.lastMap ∣_ f.smoothLocus)
  have q4Impl : Dense (⇑B'.lastMap ⁻¹' (f.smoothLocus : Set X)) := by
    have hpre : ⇑B'.lastMap ⁻¹' (f.smoothLocus : Set X)
        = ⇑ε.inv ⁻¹' (⇑B.lastMap ⁻¹' (f.smoothLocus : Set X)) := by
      rw [hmapImpl]
      ext x
      simp
    rw [hpre]
    exact hd.preimage (isOpenMap_iso_hom ε.symm)
  have q5 : B'.CentersLieOver ((smoothLocusComplement f : TopologicalSpace.Closeds X) : Set X) := by
    obtain ⟨hL, eiso, h0, hstepImpl, hcen⟩ := h
    intro i hi x hx
    have hi' : i < B.length := by omega
    have hy := inv_mem_support_comap_of_iso (eiso i hi'.le) (B'.center i) hx
    rw [hcen i hi'] at hy
    have hptImpl := hc i hi' _ hy
    have hkeyImpl : (eiso i hi'.le).hom ≫ B'.objSpec i = B.objSpec i :=
      sEqObjSpec eiso h0 hstepImpl i hi'.le
    have hinv : (eiso i hi'.le).inv ≫ B.objSpec i = B'.objSpec i := by
      rw [← hkeyImpl, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hvalImpl : B'.objSpec i x = B.objSpec i ((eiso i hi'.le).inv x) := by
      rw [← hinv]
      simp
    rw [hvalImpl]
    exact hptImpl
  have q6 : IsStrictNormalCrossingsDivisor (reducedInverseImage B'.lastMap (smoothLocusComplement f)) := by
    rw [hmapImpl]
    exact isStrictNormalCrossingsDivisor_reducedInverseImage_iso_inv_comp ε B.lastMap (smoothLocusComplement f) hsnc
  exact ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩

end FunctorialResolution

end
