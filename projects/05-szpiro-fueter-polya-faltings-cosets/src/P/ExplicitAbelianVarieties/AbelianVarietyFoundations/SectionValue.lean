import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.NumberFieldPrimeCondition

section

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry MonObj

structure IrredInlCondition (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] IrredInlCondition.grp IrredInlCondition.proper IrredInlCondition.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : IrredInlCondition F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev IrredInlCondition.PointsImpl (A : IrredInlCondition F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def NullCondition {A : IrredInlCondition F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.PointsImpl i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def _root_.ExplicitBounds.GroundNumberFieldCondition.restrictImpl {k M : intermediateFieldAlgebraicClosure_2} (h : k ≤ M) :
    algebraicClosureInProof_2 M →* algebraicClosureInProof_2 k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end ExplicitBounds.AbelianVarietyImpl

end

namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem geometricallyIntegral_2 {F : Type} [Field F] {X Y : Scheme}
    (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end ExplicitBounds.AbelianVarietyImpl

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def _root_.ExplicitBounds.GroundNumberFieldCondition.RootExplicitBoundsCondition (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def IrredInlCondition.RangePointsCondition (A : IrredInlCondition F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) :
    Prop :=
  ∀ ψ ∈ subgroupRingAut_3 (Set.range i), GroundNumberFieldCondition.RootExplicitBoundsCondition e 1 ψ → ∀ P : A.PointsImpl i, P ^ N = 1 →
    NullCondition ψ P P

end

def NumberFieldPrimeCondition_15 : Prop :=
  ∀ (M : intermediateFieldAlgebraicClosure_2) [NumberField M] (A : IrredInlCondition M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : algebraicClosureInProof →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p →
      A.RangePointsCondition (algebraMap M algebraicClosureInProof) e N

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : IrredInlCondition F} {i : F →+* Ω}

noncomputable def overSpec_15 (ψ : subgroupRingAut_3 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def pointsInProof_8 (A : IrredInlCondition F) (ψ : subgroupRingAut_3 (Set.range i)) :
    A.PointsImpl i →* A.PointsImpl i where
  toFun P := overSpec_15 ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem nullConditionIffPoints (ψ : subgroupRingAut_3 (Set.range i)) {P Q : A.PointsImpl i} :
    NullCondition ψ.1 P Q ↔ pointsInProof_8 A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

end ExplicitBounds.AbelianVarietyImpl

end

end

section

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specInProof_4 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev overSpec_4 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specInProof_4 i)

noncomputable def specInProof_8 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    overSpec_4 i' ⟶ overSpec_4 i :=
  Over.homMk (specInProof_4 ψ) (by
    simp only [Over.mk_hom, specInProof_4, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def AdditiveOverSpecCarrier_2 (A : IrredInlCondition F) (i : F →+* R) : Type := Additive (overSpec_4 i ⟶ A.X)

open MonObj in
noncomputable instance (A : IrredInlCondition F) (i : F →+* R) : AddCommGroup (AdditiveOverSpecCarrier_2 A i) :=
  inferInstanceAs (AddCommGroup (Additive (overSpec_4 i ⟶ A.X)))

def AdditiveOverSpecCarrier_2.overSpec_3 {A : IrredInlCondition F} {i : F →+* R} (P : AdditiveOverSpecCarrier_2 A i) :
    overSpec_4 i ⟶ A.X := Additive.toMul P

noncomputable def AdditiveOverSpecCarrier_2.specInProof_2 {A : IrredInlCondition F} {i : F →+* R} (P : AdditiveOverSpecCarrier_2 A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.overSpec_3.left

theorem AdditiveOverSpecCarrier_2.ext {A : IrredInlCondition F} {i : F →+* R} {P Q : AdditiveOverSpecCarrier_2 A i}
    (h : P.specInProof_2 = Q.specInProof_2) : P = Q :=
  Over.OverMorphism.ext (f := P.overSpec_3) (g := Q.overSpec_3) h

noncomputable def AdditiveOverSpecCarrier_2.toFunAdditive (A : IrredInlCondition F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : AdditiveOverSpecCarrier_2 A i →+ AdditiveOverSpecCarrier_2 A i' where
  toFun P := Additive.ofMul (specInProof_8 ψ h ≫ P.overSpec_3)
  map_zero' := MonObj.comp_one (specInProof_8 ψ h)
  map_add' P Q := MonObj.comp_mul (specInProof_8 ψ h) P.overSpec_3 Q.overSpec_3

noncomputable def topologicalKrullDimUnbotD_3 (A : IrredInlCondition F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : intermediateFieldAlgebraicClosure_2}

abbrev AlgebraMapCarrier (A : IrredInlCondition K) : Type := AdditiveOverSpecCarrier_2 A (algebraMap K algebraicClosureInProof)

theorem algebraMapIdentity_251 (g : algebraicClosureInProof_2 K) :
    (g.1 : algebraicClosureInProof →+* algebraicClosureInProof).comp (algebraMap K algebraicClosureInProof) = algebraMap K algebraicClosureInProof :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : IrredInlCondition K) : DistribMulAction (algebraicClosureInProof_2 K) (AlgebraMapCarrier A) where
  smul g P := AdditiveOverSpecCarrier_2.toFunAdditive A (g.1 : algebraicClosureInProof →+* algebraicClosureInProof) (algebraMapIdentity_251 g) P
  one_smul P := by
    apply AdditiveOverSpecCarrier_2.ext
    show specInProof_4 (RingHom.id algebraicClosureInProof) ≫ P.specInProof_2 = _
    simp [specInProof_4]
  mul_smul g h P := by
    apply AdditiveOverSpecCarrier_2.ext
    show specInProof_4 ((g.1 : algebraicClosureInProof →+* algebraicClosureInProof).comp (h.1 : algebraicClosureInProof →+* algebraicClosureInProof)) ≫
      P.specInProof_2 =
      specInProof_4 (g.1 : algebraicClosureInProof →+* algebraicClosureInProof) ≫ specInProof_4
        (h.1 : algebraicClosureInProof →+* algebraicClosureInProof) ≫ P.specInProof_2
    simp [specInProof_4]
  smul_zero g := map_zero (AdditiveOverSpecCarrier_2.toFunAdditive A _ (algebraMapIdentity_251 g))
  smul_add g := map_add (AdditiveOverSpecCarrier_2.toFunAdditive A _ (algebraMapIdentity_251 g))

abbrev PlaceImpl (K : intermediateFieldAlgebraicClosure_2) := HeightOneSpectrum (𝓞 K)

structure SubalgebraValuationCondition (w : PlaceImpl K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : algebraicClosureInProof →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : algebraicClosureInProof)‖ < 1

attribute [instance] SubalgebraValuationCondition.prime

def PrimeSubmoduleDepCondition_3 (w : PlaceImpl K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def cardAsIdeal (w : PlaceImpl K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def ValuationCondition_9 (w : PlaceImpl K) (g : algebraicClosureInProof_2 K) : Prop :=
  ∃ E : SubalgebraValuationCondition w, ExplicitBoundsCondition_4 E.e 1 g.1

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : intermediateFieldAlgebraicClosure_2}
section Neron

open Classical in
noncomputable def sectionValueImpl {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure AbelianVarietyToOverOpensToOverData {X : IrredInlCondition F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ AdditiveOverSpecCarrier_2 X σ) : Prop where
  surj : Function.Surjective u
  differentiableAtGtTop : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).specInProof_2 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => sectionValueImpl (u z).specInProof_2 V s)
      {z | ⊤ ≤ (u z).specInProof_2 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).specInProof_2 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => sectionValueImpl (u z).specInProof_2 U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0

end Neron

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem specIdentity_4 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specInProof_4 g ≫ specInProof_4 f = specInProof_4 (g.comp f) := by
  simp only [specInProof_4, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem specIdentity_8 {A : IrredInlCondition K} {i : K →+* R} (P : AdditiveOverSpecCarrier_2 A i) :
    P.specInProof_2 ≫ A.X.hom = specInProof_4 i :=
  Over.w P.overSpec_3

end

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : intermediateFieldAlgebraicClosure_2}

structure OpensExpMonObjData (X : IrredInlCondition K) where
  U : X.X.left.Opens
  t : Fin (topologicalKrullDimUnbotD_3 X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (topologicalKrullDimUnbotD_3 X) → ℂ) →+ AdditiveOverSpecCarrier_2 X σ, AbelianVarietyToOverOpensToOverData t u

def ExplicitBoundsAbelianVariety_3 : Prop := ∀ (K : intermediateFieldAlgebraicClosure_2) (X : IrredInlCondition K), Nonempty (OpensExpMonObjData X)

def OpensDiscreteTopologyCondition : Prop :=
  ∀ (K : intermediateFieldAlgebraicClosure_2) (X : IrredInlCondition K) (U : X.X.left.Opens) (t : Fin (topologicalKrullDimUnbotD_3 X) →
    Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (topologicalKrullDimUnbotD_3 X) → ℂ) →+ AdditiveOverSpecCarrier_2 X σ), AbelianVarietyToOverOpensToOverData t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (topologicalKrullDimUnbotD_3 X) → ℂ)) = ⊤

def IsAlgClosedCardCondition : Prop :=
  ∀ (K : intermediateFieldAlgebraicClosure_2) (X : IrredInlCondition K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := AdditiveOverSpecCarrier_2 X i) n).ker = n ^ (2 * topologicalKrullDimUnbotD_3 X)

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField IsDedekindDomain

def SurjectiveNsmulAddMonoidHomCondition_2 : Prop :=
  ∀ (K : intermediateFieldAlgebraicClosure_2) (A : IrredInlCondition K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := AlgebraMapCarrier A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := AlgebraMapCarrier A) n).ker = n ^ (2 * topologicalKrullDimUnbotD_3 A)

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : intermediateFieldAlgebraicClosure_2}

theorem pIdentity_7 {A : IrredInlCondition K} (P : AlgebraMapCarrier A) :
    ∃ S : Finset algebraicClosureInProof, ∀ g : algebraicClosureInProof_2 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of algebraicClosureInProof)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.specInProof_2 x))
  have hr : Set.range P.specInProof_2 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.specInProof_2 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.specInProof_2 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K algebraicClosureInProof) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact specIdentity_8 P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => AdditiveOverSpecCarrier_2.ext ?_⟩
  show specInProof_4 (g.1 : algebraicClosureInProof →+* algebraicClosureInProof) ≫ P.specInProof_2 = _
  rw [← e, ← Category.assoc, specInProof_4, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y :=
      congrArg (fun f : CommRingCat.of K ⟶ .of algebraicClosureInProof => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end ExplicitBounds.AbelianVarietyImpl

end

namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry Matrix
variable {f f' : ℂ → ℂ → ℂ}
section

theorem sectionValueIdentity_5 {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (specInProof_4 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, sectionValueImpl (specInProof_4 σ ≫ x) U s = σ (sectionValueImpl x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : specInProof_4 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (specInProof_4 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [sectionValueImpl, sectionValueImpl, dite_eq_left h', dite_eq_left h,
    ← Scheme.Hom.appLE_comp_appLE (specInProof_4 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end

end ExplicitBounds.AbelianVarietyImpl

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField
variable {K : intermediateFieldAlgebraicClosure_2}

theorem nsmulAddMonoidHomInProof_2 (h : SurjectiveNsmulAddMonoidHomCondition_2) (X : IrredInlCondition K) {n : ℕ}
    (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := AlgebraMapCarrier X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem pIdentity_5 {X : IrredInlCondition K} {s : Set (AlgebraMapCarrier X)} (hs : s.Finite) :
    ∃ S : Finset algebraicClosureInProof, ∀ g : algebraicClosureInProof_2 K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : AlgebraMapCarrier X => pIdentity_7 P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField
variable {K : intermediateFieldAlgebraicClosure_2}

abbrev SubalgebraValuationCondition.MonObjCondition {w : PlaceImpl K} (E : SubalgebraValuationCondition w) (g : algebraicClosureInProof_2 K) : Prop :=
  ExplicitBoundsCondition_4 E.e 1 g.1

end ExplicitBounds.AbelianVarietyImpl

end

end
