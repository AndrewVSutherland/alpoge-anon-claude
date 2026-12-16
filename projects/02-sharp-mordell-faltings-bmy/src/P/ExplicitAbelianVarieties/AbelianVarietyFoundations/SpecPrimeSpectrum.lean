import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder

namespace ExplicitBounds.AbelianVarietyImpl.Affine

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev specInProof_6 (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem specIdentity_7 (f : R →+* S) (g : S →+* T) :
    specInProof_6 (g.comp f) = specInProof_6 g ≫ specInProof_6 f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem fEqG_8 {f g : R →+* S} (h : specInProof_6 f = specInProof_6 g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem hEqSpec_4 (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = specInProof_6 f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem wIdentity_13 {w w' : R →+* S}
    (h : specInProof_6 w ≫ ι = specInProof_6 w' ≫ ι) : w = w' :=
  fEqG_8 ((cancel_mono ι).1 h)

theorem hEqSpec_2 (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = specInProof_6 w ≫ ι := by
  obtain ⟨w, hw⟩ := hEqSpec_4 (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem hEqSpec_3 [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = specInProof_6 w ≫ ι := by
  refine hEqSpec_2 ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem specDistinct (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, specInProof_6 z ≫ h = specInProof_6 w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ :=
    hEqSpec_2 ι (specInProof_6 (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [specIdentity_7, Category.assoc, ← hρ, ← Category.assoc, ← specIdentity_7,
      IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem qMemV_4 {μ : S →+* T} (hμ : Function.Surjective μ)
    {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ)
      (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem qMemV_2 {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure SpecAlgImmData {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [imm : IsOpenImmersion ι]
  comp : ι ≫ s = specInProof_6 (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] SpecAlgImmData.ring SpecAlgImmData.alg SpecAlgImmData.imm

theorem rangeMembership_10 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → SpecAlgImmData s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : SpecAlgImmData s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := hEqSpec_4 (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (specInProof_6 a) := ha ▸ inferInstance
    let _ := a.toAlgebra
    have h2 : Algebra.FiniteType M R :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
    obtain ⟨t, ht⟩ := h2.out
    refine ⟨⟨R, ι, ha, t.card, fun i => t.equivFin.symm i, ?_⟩, hy⟩
    rw [← ht]
    congr 1
    ext z
    exact ⟨fun ⟨i, e⟩ => e ▸ (t.equivFin.symm i).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩
  choose C hC using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (C y).ι)
    (fun y => (C y).ι.isOpenEmbedding.isOpen_range) fun y _ => Set.mem_iUnion.2 ⟨y, hC y⟩
  refine ⟨t, inferInstance, fun j => C j, fun y => ?_⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨j, hj⟩, h⟩

theorem pEqSpec {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M))
    [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = specInProof_6 (O.subtype.comp a)) :
      ∃ Q : Spec (.of O) ⟶ X, P = specInProof_6 O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, specInProof_6 a, ⟨h.trans (specIdentity_7 _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end ExplicitBounds.AbelianVarietyImpl.Affine

namespace ExplicitBounds.DimCondition

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def subgroupRingAut_2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev AlgebraicClosureCarrier := AlgebraicClosure ℚ

abbrev intermediateFieldInProof_5 := IntermediateField ℚ AlgebraicClosureCarrier

noncomputable abbrev explicitBoundsDimCondition (k : intermediateFieldInProof_5) := subgroupRingAut_2 (k : Set AlgebraicClosureCarrier)

def ExplicitBoundsDimConditionCondition {p : ℕ} [Fact p.Prime] (e : AlgebraicClosureCarrier →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgebraicClosureCarrier) :
    Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure OverSpecGrpData (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] OverSpecGrpData.grp OverSpecGrpData.proper OverSpecGrpData.integral

section CharZeroDerivationCondition
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specInProof_5 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev overSpec_6 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specInProof_5 i)

noncomputable def overSpec_7 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    overSpec_6 i' ⟶ overSpec_6 i :=
  Over.homMk (specInProof_5 ψ) (by
    simp only [Over.mk_hom, specInProof_5, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end CharZeroDerivationCondition

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : OverSpecGrpData F) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def AdditiveOverSpecCarrier (A : OverSpecGrpData F) (i : F →+* R) : Type := Additive (overSpec_6 i ⟶ A.X)

open MonObj in
noncomputable instance (A : OverSpecGrpData F) (i : F →+* R) : AddCommGroup (AdditiveOverSpecCarrier A i) :=
  inferInstanceAs (AddCommGroup (Additive (overSpec_6 i ⟶ A.X)))

def AdditiveOverSpecCarrier.overSpec_3 {A : OverSpecGrpData F} {i : F →+* R} (P : AdditiveOverSpecCarrier A i) :
    overSpec_6 i ⟶ A.X := Additive.toMul P

noncomputable def AdditiveOverSpecCarrier.specInProof_2 {A : OverSpecGrpData F} {i : F →+* R}
    (P : AdditiveOverSpecCarrier A i) : Spec (.of R) ⟶ A.X.left :=
  P.overSpec_3.left

theorem AdditiveOverSpecCarrier.ext {A : OverSpecGrpData F} {i : F →+* R} {P Q : AdditiveOverSpecCarrier A i}
    (h : P.specInProof_2 = Q.specInProof_2) : P = Q :=
  Over.OverMorphism.ext (f := P.overSpec_3) (g := Q.overSpec_3) h

noncomputable def AdditiveOverSpecCarrier.toFunAdditive (A : OverSpecGrpData F) {i : F →+* R} {i' : F →+* R'}
    (ψ : R →+* R')
    (h : ψ.comp i = i') : AdditiveOverSpecCarrier A i →+ AdditiveOverSpecCarrier A i' where
  toFun P := Additive.ofMul (overSpec_7 ψ h ≫ P.overSpec_3)
  map_zero' := MonObj.comp_one (overSpec_7 ψ h)
  map_add' P Q := MonObj.comp_mul (overSpec_7 ψ h) P.overSpec_3 Q.overSpec_3

noncomputable def topologicalKrullDimUnbotD (A : OverSpecGrpData F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : intermediateFieldInProof_5}

abbrev AlgebraMapCarrier_2 (A : OverSpecGrpData K) : Type := AdditiveOverSpecCarrier A (algebraMap K AlgebraicClosureCarrier)

theorem algebraMapIdentity_65 (g : explicitBoundsDimCondition K) :
    (g.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier).comp (algebraMap K AlgebraicClosureCarrier) = algebraMap K AlgebraicClosureCarrier :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : OverSpecGrpData K) :
    DistribMulAction (explicitBoundsDimCondition K) (AlgebraMapCarrier_2 A) where
  smul g P := AdditiveOverSpecCarrier.toFunAdditive A (g.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) (algebraMapIdentity_65 g) P
  one_smul P := by
    apply AdditiveOverSpecCarrier.ext
    show specInProof_5 (RingHom.id AlgebraicClosureCarrier) ≫ P.specInProof_2 = _
    simp [specInProof_5]
  mul_smul g h P := by
    apply AdditiveOverSpecCarrier.ext
    show specInProof_5 ((g.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier).comp (h.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier)) ≫ P.specInProof_2 =
      specInProof_5 (g.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ specInProof_5 (h.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ P.specInProof_2
    simp [specInProof_5]
  smul_zero g := map_zero (AdditiveOverSpecCarrier.toFunAdditive A _ (algebraMapIdentity_65 g))
  smul_add g := map_add (AdditiveOverSpecCarrier.toFunAdditive A _ (algebraMapIdentity_65 g))

abbrev heightOneSpectrum_2 (K : intermediateFieldInProof_5) := HeightOneSpectrum (𝓞 K)

structure CharZeroIsAlgClosedCondition_7 (w : heightOneSpectrum_2 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : AlgebraicClosureCarrier →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosureCarrier)‖ < 1

attribute [instance] CharZeroIsAlgClosedCondition_7.prime

def AsIdealCondition (w : heightOneSpectrum_2 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def ExplicitBoundsDimConditionCondition_2 (w : heightOneSpectrum_2 K) (g : explicitBoundsDimCondition K) : Prop :=
  ∃ E : CharZeroIsAlgClosedCondition_7 w, ExplicitBoundsDimConditionCondition E.e 1 g.1

def ExplicitBoundsDimConditionCondition_3 (A : OverSpecGrpData K) (w : heightOneSpectrum_2 K) (g : explicitBoundsDimCondition K) : Prop :=
  ∀ (n : ℕ) (P : AlgebraMapCarrier_2 A), ¬ AsIdealCondition w n → n • P = 0 → g • P = P

def RangePointsCondition (A : OverSpecGrpData K) (w : heightOneSpectrum_2 K) : Prop :=
  ∀ g, ExplicitBoundsDimConditionCondition_2 w g → ExplicitBoundsDimConditionCondition_3 A w g

open Classical in
noncomputable def subalgebraMetric {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IntermediateFieldOpensSurjSpecData {F : intermediateFieldInProof_5} {X : OverSpecGrpData F} {σ : F →+* ℂ} {I : Type}
    [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ AdditiveOverSpecCarrier X σ) : Prop where
  surj : Function.Surjective u
  differentiableAtGtTop : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).specInProof_2 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => subalgebraMetric (u z).specInProof_2 V s) {z | ⊤ ≤ (u z).specInProof_2 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).specInProof_2 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => subalgebraMetric (u z).specInProof_2 U (t i)) (ContinuousLinearMap.id ℂ (I →
    ℂ)) 0

end ExplicitBounds.DimCondition
