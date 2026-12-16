import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace FunctorialResolution

noncomputable section

def idealSheafData {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    X'.IdealSheafData :=
  Z.comap f

theorem comapIdentity_3 {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    idealSheafData f Z = Z.comap f := rfl

def comapSubscheme_2 {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    ((J.comap f).subscheme).Opens :=
  (J.comap f).subschemeι ⁻¹ᵁ (Z.comap f).support.compl

theorem comapSubschemeEqComap {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    comapSubscheme_2 f Z J =
      (J.comap f).subschemeι ⁻¹ᵁ (Z.comap f).support.compl := rfl

def comapSubschemeToScheme {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    (comapSubscheme_2 f Z J).toScheme ⟶ X' :=
  (comapSubscheme_2 f Z J).ι ≫ (J.comap f).subschemeι

theorem comapSubschemeIdentity {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    comapSubschemeToScheme f Z J =
      (comapSubscheme_2 f Z J).ι ≫ (J.comap f).subschemeι := rfl

def strictTransform {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    X'.IdealSheafData :=
  (comapSubschemeToScheme f Z J).ker

theorem strictTransformEqKer {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    strictTransform f Z J = (comapSubschemeToScheme f Z J).ker := rfl

def idealSheafData_8 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  (I.subschemeι ≫ f).ker

theorem subschemeIdentity_8 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    idealSheafData_8 f I = (I.subschemeι ≫ f).ker := rfl

private theorem lift_compImpl {X Y Z : Scheme.{u}} (f : X ⟶ Z) [IsClosedImmersion f] (g : Y ⟶ Z)
    (h : Scheme.Hom.ker f ≤ Scheme.Hom.ker g) : IsClosedImmersion.lift f g h ≫ f = g := by
  simp

private theorem schemeBound_5 {X Y W Z : Scheme.{u}} (f : X ⟶ Y) [Mono f] (g : Z ⟶ Y)
    (ι : W ⟶ X) (m : Z ⟶ W) (hfac : m ≫ ι ≫ f = g) :
    Scheme.Hom.ker ι ≤ Scheme.Hom.ker (pullback.fst f g) := by
  have hu : pullback.snd f g ≫ m ≫ ι = pullback.fst f g := by
    rw [← cancel_mono f]
    simp only [Category.assoc]
    rw [hfac, pullback.condition]
  rw [← hu]
  exact le_trans (Scheme.Hom.le_ker_comp m ι)
    (Scheme.Hom.le_ker_comp (pullback.snd f g) (m ≫ ι))

theorem subschemeEqI {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  refine le_antisymm (Scheme.IdealSheafData.comap_map_le I f) ?_
  have hle : Scheme.Hom.ker (I.subschemeι ≫ f) ≤ Scheme.Hom.ker (I.map f).subschemeι :=
    le_of_eq (by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_comp,
        Scheme.IdealSheafData.ker_subschemeι])
  have hcomap : (I.map f).comap f =
      Scheme.Hom.ker (pullback.fst f (I.map f).subschemeι) := rfl
  rw [hcomap]
  refine le_trans (le_of_eq (Scheme.IdealSheafData.ker_subschemeι I).symm) ?_
  exact schemeBound_5 f (I.map f).subschemeι I.subschemeι
    (IsClosedImmersion.lift (I.subschemeι ≫ f) (I.map f).subschemeι hle)
    (lift_compImpl (I.subschemeι ≫ f) (I.map f).subschemeι hle)

theorem comapEqI {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (I : X.IdealSheafData) : (idealSheafData_8 f I).comap f = I :=
  subschemeEqI f I

def ComapCondition {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData)
    (J' : X'.IdealSheafData) : Prop :=
  idealSheafData f Z * J' = J.comap f

theorem comapConditionIffComap {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData)
    (J' : X'.IdealSheafData) :
    ComapCondition f Z J J' ↔ idealSheafData f Z * J' = J.comap f := Iff.rfl

theorem comapLeStrictTransform {X X₁ : Scheme.{u}} (p : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    D.comap p ≤ strictTransform p Z D := by
  rw [strictTransformEqKer, comapSubschemeIdentity]
  have h := Scheme.Hom.le_ker_comp (comapSubscheme_2 p Z D).ι (D.comap p).subschemeι
  rwa [Scheme.IdealSheafData.ker_subschemeι] at h

private theorem idealBound_14 {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.affineOpens) : I.ideal U ≤ J.ideal U := h U

private theorem tEqZero_12 {R : Type u} [CommRing R] {v t : R}
    (hvImpl : IsUnit v) (h : v * t = 0) : t = 0 := by
  obtain ⟨u, rfl⟩ := hvImpl
  have h1 : (↑u⁻¹ : R) * ((u : R) * t) = 0 := by rw [h, mul_zero]
  rwa [← mul_assoc, Units.inv_mul, one_mul] at h1

private theorem sEqZero_16 {X : Scheme.{u}} (V : X.Opens) (s : Γ(X, V))
    (hs : ∀ (w : ↥X) (hw : w ∈ V), (X.presheaf.germ V w hw).hom s = 0) : s = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf V s 0 ?_
  intro w hw
  rw [map_zero]
  exact hs w hw

private theorem isUnitPresheaf_4 {X : Scheme.{u}} {V : X.Opens}
    (a : Γ(X, V)) (y : ↥X) (hy : y ∈ V) (h : y ∈ X.basicOpen a) :
    IsUnit ((X.presheaf.germ V y hy).hom a) :=
  (X.mem_basicOpen a y hy).mp h

private theorem yMemBasicOpen_2 {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (y : ↥X) (hy : y ∈ U.1) (hI : y ∉ I.support) :
    ∃ a ∈ I.ideal U, y ∈ X.basicOpen a := by
  by_contra hcon
  push Not at hcon
  refine hI ((Scheme.IdealSheafData.mem_support_iff_of_mem hy).mpr ?_)
  rw [Scheme.mem_zeroLocus_iff]
  intro f hf
  exact hcon f hf

private theorem presheafEqStalkMap_2 {X W : Scheme.{u}} (f : W ⟶ X) (U : X.Opens) (x : Γ(X, U))
    (w : ↥W) (hw : w ∈ f ⁻¹ᵁ U) :
    (W.presheaf.germ (f ⁻¹ᵁ U) w hw).hom ((f.app U).hom x)
      = (f.stalkMap w).hom ((X.presheaf.germ U (f.base w) hw).hom x) := by
  have h := Scheme.Hom.germ_stalkMap f U w hw
  have h3 : (Scheme.Hom.app f U ≫ W.presheaf.germ (f ⁻¹ᵁ U) w hw).hom x
      = (X.presheaf.germ U (f.base w) hw ≫ Scheme.Hom.stalkMap f w).hom x := by
    rw [h]
  exact h3

private theorem mulMemIdeal_12 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (U : X.affineOpens) {a x : Γ(X, U.1)} (ha : a ∈ I.ideal U) (hx : x ∈ J.ideal U) :
    a * x ∈ (I * J).ideal U := by
  have h5 : (I * J).ideal U = I.ideal U * J.ideal U := by
    rw [Scheme.IdealSheafData.ideal_mul]
    rfl
  rw [h5]
  exact Ideal.mul_mem_mul ha hx

private theorem jLeScheme {X S : Scheme.{u}} (ι : S ⟶ X) (W : S.Opens)
    (Z' J : X.IdealSheafData) (h : Z' * J ≤ Scheme.Hom.ker ι)
    (hW : ∀ w : ↥(W.toScheme), (W.ι ≫ ι).base w ∉ Z'.support) :
    J ≤ Scheme.Hom.ker (W.ι ≫ ι) := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  rw [RingHom.mem_ker]
  refine sEqZero_16 ((W.ι ≫ ι) ⁻¹ᵁ U.1) _ ?_
  intro w hw
  obtain ⟨a, haI, hab⟩ :=
    yMemBasicOpen_2 Z' U ((W.ι ≫ ι).base w) hw (hW w)
  have hmul : a * x ∈ (Z' * J).ideal U := mulMemIdeal_12 Z' J U haI hx
  have hax : a * x ∈ (Scheme.Hom.ker ι).ideal U := idealBound_14 h U hmul
  have h0Impl : a * x ∈ RingHom.ker (((W.ι ≫ ι).app U.1).hom) :=
    Scheme.IdealSheafData.ideal_ofIdeals_le _ U
      (idealBound_14 (Scheme.Hom.le_ker_comp W.ι ι) U hax)
  have h0 : ((W.ι ≫ ι).app U.1).hom (a * x) = 0 := RingHom.mem_ker.mp h0Impl
  have h2 : ((W.ι ≫ ι).stalkMap w).hom
      ((X.presheaf.germ U.1 ((W.ι ≫ ι).base w) hw).hom (a * x)) = 0 := by
    rw [← presheafEqStalkMap_2 (W.ι ≫ ι) U.1 (a * x) w hw, h0, map_zero]
  rw [map_mul, map_mul] at h2
  rw [presheafEqStalkMap_2 (W.ι ≫ ι) U.1 x w hw]
  refine tEqZero_12 ?_ h2
  exact IsUnit.map ((W.ι ≫ ι).stalkMap w).hom
    (isUnitPresheaf_4 a ((W.ι ≫ ι).base w) hw hab)

theorem jLeStrictTransform_2 {X X₁ : Scheme.{u}} (p : X₁ ⟶ X)
    (Z D : X.IdealSheafData) (J : X₁.IdealSheafData)
    (h : idealSheafData p Z * J ≤ D.comap p) :
    J ≤ strictTransform p Z D := by
  rw [comapIdentity_3] at h
  rw [strictTransformEqKer, comapSubschemeIdentity, comapSubschemeEqComap]
  refine jLeScheme (D.comap p).subschemeι
    ((TopologicalSpace.Opens.map (D.comap p).subschemeι.base).obj (Z.comap p).support.compl)
    (Z.comap p) J ?_ ?_
  · rw [Scheme.IdealSheafData.ker_subschemeι]
    exact h
  · intro w
    exact w.2

theorem jLeStrictTransform {X X₁ : Scheme.{u}} (p : X₁ ⟶ X)
    (Z D : X.IdealSheafData) (J : X₁.IdealSheafData)
    (h : ComapCondition p Z D J) :
    J ≤ strictTransform p Z D :=
  jLeStrictTransform_2 p Z D J
    (le_of_eq ((comapConditionIffComap p Z D J).mp h))

end

end FunctorialResolution
