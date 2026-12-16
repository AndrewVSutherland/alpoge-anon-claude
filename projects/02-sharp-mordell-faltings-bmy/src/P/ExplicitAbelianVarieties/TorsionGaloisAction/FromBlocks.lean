import Mathlib.AlgebraicGeometry.SpreadingOut
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExistsMatrix
import P.ExplicitAbelianVarieties.TorsionGaloisAction.AlgebraicClosureCondition

section

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ → algebraicClosureInProof} {g : ℕ}

abbrev algebraMapAlgebraicClosure (A : IrredInlCondition K) (e : algebraicClosureInProof →+* ℂ) :=
  AdditiveOverSpecCarrier_2 A (e.comp (algebraMap K algebraicClosureInProof))

abbrev explicitBoundsAbelianVariety_2 (A : IrredInlCondition K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    algebraMapAlgebraicClosure A e →+ algebraMapAlgebraicClosure A e :=
  AdditiveOverSpecCarrier_2.toFunAdditive A (σ : ℂ →+* ℂ) (algebraMapIdentity_74 h)

structure MatrixDimKerPullbackData (A : IrredInlCondition K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e) : Prop where
  dim : topologicalKrullDimUnbotD_3 A = g
  sg : IsSymmPosDefCondition Ω
  ker : j.ker ≤ addSubgroupInProof_14 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ addSubgroupInProof_14 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    AbelianVarietyToOverOpensToOverData t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ explicitBounds_3 Ω a)

structure KerSubmoduleIsOfFinAddOrderData (A : IrredInlCondition K) (X : AddMonoidEndSubmoduleAltData M e ε (Fin g))
    (π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ submoduleInProof_55 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ submoduleInProof_55 _, π (m • l) = 0
  gEqInl : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  overSpec : ∀ (γ : algebraicClosureInProof_2 M) (σ : algebraicClosureInProof_2 K), σ.1 = γ.1 → ∀ a a' : ExplicitBoundsCarrier (Fin g),
    σ • π a = π a' → X.Φ γ a = a'
  analyticAtGtPolynomial : ∃ j, MatrixDimKerPullbackData A X.Ω j ∧ ∀ a, AdditiveOverSpecCarrier_2.toFunAdditive A e rfl (π a) = j (explicitBounds_6 a)

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K F M M' : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev grpProper (A : OverSpecGrpData K) : IrredInlCondition K := ⟨A.X, A.grp, A.proper, A.integral⟩

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K F M M' : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e}
  {j' : FinInProof (Fin g') →+ algebraMapAlgebraicClosure B e} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {Y : AddMonoidEndSubmoduleAltData M' e ε (Fin g')}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {π' : ExplicitBoundsCarrier (Fin g') →+ AlgebraMapCarrier B}

theorem nDistinct_2 (h : KerSubmoduleIsOfFinAddOrderData A X π) (a) :
    ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := mNeSubmodule a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

end

section

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K F M M' : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e}
  {j' : FinInProof (Fin g') →+ algebraMapAlgebraicClosure B e} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {Y : AddMonoidEndSubmoduleAltData M' e ε (Fin g')}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {π' : ExplicitBoundsCarrier (Fin g') →+ AlgebraMapCarrier B}
section
open Limits MonObj

private theorem yEqSpec {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z)
    {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = specInProof_4 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by
    rw [specInProof_4, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

private theorem aEqB_123 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : specInProof_4 a = specInProof_4 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem epiSpec_2 {L : Type} [Field L] (i : L →+* ℂ) : Epi (specInProof_4 i) := by
  have : Flat (specInProof_4 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (specInProof_4 i) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

private theorem specEqY {Z : Scheme.{0}} {L : Type} [Field L]
    (i : L →+* ℂ)
    (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → specInProof_4 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, specInProof_4 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := yEqSpec y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using powMemK 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, specIdentity_4] at this
      exact RingHom.congr_fun (aEqB_123 this) r
  refine ⟨specInProof_4 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ,
    ?_⟩
  rw [← Category.assoc, specIdentity_4]
  exact congrArg (specInProof_4 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

private theorem specIdentity_49 {W : Scheme.{0}} [IsIntegral W]
    (t : W ⟶ Spec (.of algebraicClosureInProof))
    [LocallyOfFiniteType t]
    (e : algebraicClosureInProof →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (specInProof_4 i ≫ W.fromSpecStalk _) ≫ t = specInProof_4 e ∧
        IsDominant (specInProof_4 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, specInProof_4 (σ : ℂ →+* ℂ) ≫ specInProof_4 i ≫ W.fromSpecStalk _ = ξ := by
  have := countableAlgebraicClosure_2
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of algebraicClosureInProof), ⊤) :=
      (Scheme.ΓSpecIso (.of algebraicClosureInProof)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of algebraicClosureInProof), ⊤)) :=
      Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := rangeIdentity_95 e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have i1Impl : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((i1Impl _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact specIdentity_4 (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := existsExplicitBounds (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, specIdentity_4, ← hb]
    exact congrArg (specInProof_4 · ≫ _) (RingHom.ext (g := b.hom) hσ)

private theorem existsGlueMorphismsIsReducedOfIsOpen {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (z1Impl : ∀ i, ζ i ≫ C.f i = ξ) (z2Impl : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have existsCastSubmatrix := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (z1Impl P).trans (z1Impl P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, z1Impl]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, z2Impl, z2Impl]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% existsCastSubmatrix P, w], existsCastSubmatrix⟩

def overSpec_14 {T : Scheme.{0}} (t : T ⟶ Spec (.of algebraicClosureInProof)) (P : AlgebraMapCarrier A) :
    Over.mk (t ≫ specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ overSpec_4 (algebraMap K algebraicClosureInProof)) ≫ P.overSpec_3

private theorem overSpecEqSpec {T : Scheme.{0}} {t : T ⟶ Spec (.of algebraicClosureInProof)} {R : Type}
    [CommRing R] {c : algebraicClosureInProof →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specInProof_4 c) {a}
      (ha : c.comp (algebraMap K algebraicClosureInProof) = a)
    (x : Over.mk (t ≫ specInProof_4 (algebraMap K algebraicClosureInProof)) ⟶ A.X) {Q : AdditiveOverSpecCarrier_2 A a}
      (h : s ≫ x.left = Q.specInProof_2)
    (P : AlgebraMapCarrier A) :
      s ≫ (x * overSpec_14 t P).left = (Q + AdditiveOverSpecCarrier_2.toFunAdditive A c ha P).specInProof_2 := by
  have := MonObj.comp_mul (overSpecOver t ha s hs) x (overSpec_14 t P)
  rw [show overSpecOver t ha s hs ≫ x = Q.overSpec_3 from Over.OverMorphism.ext h,
    show overSpecOver t ha s hs ≫ overSpec_14 t P = (AdditiveOverSpecCarrier_2.toFunAdditive A c ha P).overSpec_3
      from Over.OverMorphism.ext
      ((Category.assoc s t P.specInProof_2).symm.trans (congrArg (· ≫ P.specInProof_2) hs))] at this
  exact congrArg CommaMorphism.left this

private theorem ringHomEqP_5 (P : AlgebraMapCarrier A) :
    AdditiveOverSpecCarrier_2.toFunAdditive A (RingHom.id algebraicClosureInProof) (ringHomEqAlgebraMap_2 K) P = P :=
  AdditiveOverSpecCarrier_2.ext ((congrArg (· ≫ P.specInProof_2) (specIdentity_12 algebraicClosureInProof)).trans
    (Category.id_comp _))

def fromBlocksInProof_5 (P : AlgebraMapCarrier A) : schemeInProof_12 A ⟶ schemeInProof_12 A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * overSpec_14
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem fromBlocksEqPullback (P : AlgebraMapCarrier A) :
    fromBlocksInProof_5 P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem fromBlocksEqAdd {R : Type} [CommRing R] {c : algebraicClosureInProof →+* R} {a}
    (ha : c.comp (algebraMap K algebraicClosureInProof) = a) (Q : AdditiveOverSpecCarrier_2 A a) (P : AlgebraMapCarrier A) :
    pointFractionRing c ha Q ≫ fromBlocksInProof_5 P = pointFractionRing c ha (Q + AdditiveOverSpecCarrier_2.toFunAdditive A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, fromBlocksInProof_5, pullback.lift_fst, pullbackEqSpec]
      exact overSpecEqSpec (pullbackEqSpec_2 _ _ _) ha _ (pullbackEqSpec _ _ _) P)
  (by rw [Category.assoc, fromBlocksEqPullback, pullbackEqSpec_2, pullbackEqSpec_2])

private theorem fromBlocksIdentity_23 {P Q : AlgebraMapCarrier A} (h : P + Q = 0) :
    fromBlocksInProof_5 P ≫ fromBlocksInProof_5 Q = 𝟙 _ := pullback.hom_ext
  (fEqG_14 (by
    simp only [Category.assoc, pullback.condition, fromBlocksEqPullback_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, fromBlocksEqAdd_assoc, fromBlocksEqAdd_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, fromBlocksEqPullback, fromBlocksEqPullback, Category.id_comp])

instance (P : AlgebraMapCarrier A) : IsIso (fromBlocksInProof_5 P) :=
  ⟨fromBlocksInProof_5 (-P), fromBlocksIdentity_23 (add_neg_cancel P),
    fromBlocksIdentity_23 (neg_add_cancel P)⟩

private theorem sIdentity_85 {R : Type} [CommRing R] {c : algebraicClosureInProof →+* R} {a}
    (ha : c.comp (algebraMap K algebraicClosureInProof) = a)
    {s : Spec (.of R) ⟶ schemeInProof_12 A} (hs : s ≫ pullback.snd _ _ = specInProof_4 c) :
      ∃ Q, s = pointFractionRing c ha Q :=
  ⟨overHomMk_2 (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, specIdentity_4, ha]),
    pullback.hom_ext (by rw [pullbackEqSpec]; rfl) (by rw [pullbackEqSpec_2, hs])⟩

theorem existsEpiSpecSpec (f : algebraMapAlgebraicClosure A e →+ algebraMapAlgebraicClosure B e)
    (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (explicitBoundsAbelianVariety_2 A (fun z _ => k z) Q) = explicitBoundsAbelianVariety_2 B (fun z _ => k z) (f Q)) :
    ∃ φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B, PullbackSpecCondition φ ∧ ∀ P,
      AdditiveOverSpecCarrier_2.toFunAdditive B e rfl (φ P) = f (AdditiveOverSpecCarrier_2.toFunAdditive A e rfl P) := by
  have := epiSpec_2 e
  choose φ hφ using fun P : AlgebraMapCarrier A => show ∃ R,
    AdditiveOverSpecCarrier_2.toFunAdditive B e rfl R = f (AdditiveOverSpecCarrier_2.toFunAdditive A e rfl P) by
    obtain ⟨y, hy⟩ :=
      specEqY e (f (AdditiveOverSpecCarrier_2.toFunAdditive A e rfl P)).specInProof_2 fun σ
      k => congrArg AdditiveOverSpecCarrier_2.specInProof_2
      ((h σ k _).symm.trans (congrArg f (hIdentity_4 (RingHom.ext k) _ _ rfl P)))
    exact ⟨overHomMk_2 y (by
      rw [← cancel_epi (specInProof_4 e), reassoc_of% hy, specIdentity_8,
        specIdentity_4]),
      AdditiveOverSpecCarrier_2.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => injectiveInProof_10 B e rfl (by
    simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, i1Impl, i2Impl, i3Impl⟩ := specIdentity_49 (pullback.snd _ _ : schemeInProof_12 A ⟶ _) e
  obtain ⟨Q, hQ⟩ := sIdentity_85 rfl i1Impl
  have mv : ∀ (σ : RingAut ℂ) R,
    specInProof_4 (σ : ℂ →+* ℂ) ≫ pointFractionRing e rfl Q = pointFractionRing e rfl R →
      specInProof_4 (σ : ℂ →+* ℂ) ≫ (f Q).specInProof_2 = (f R).specInProof_2 := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, pullbackEqSpec_2, pullbackEqSpec, specIdentity_4] at k k'
    exact congrArg AdditiveOverSpecCarrier_2.specInProof_2
      ((h σ (RingHom.congr_fun (aEqB_123 k)) Q).symm.trans
      (congrArg f (AdditiveOverSpecCarrier_2.ext k')))
  obtain ⟨y, hy⟩ := specEqY i (f Q).specInProof_2 fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, specIdentity_4, RingHom.ext (f := RingHom.comp _ i) k])
  have := epiSpec_2 i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : schemeInProof_12 A ⟶ _) ≫ specInProof_4 (algebraMap F algebraicClosureInProof)) B.X.hom
      (x := genericPoint _) y
    ((cancel_epi (specInProof_4 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, specIdentity_8, ← specIdentity_4, ← i1Impl, Category.assoc,
        Category.assoc])))
  obtain ⟨ξ, n1, n2Impl⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = pointFractionRing e rfl Q ∧
    ξ ≫ ρ = (f Q).specInProof_2 :=
    ⟨specInProof_4 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at i2Impl i3Impl
  let t := U.ι ≫ (pullback.snd _ _ : schemeInProof_12 A ⟶ _)
  let r : Over.mk (t ≫ specInProof_4 (algebraMap F algebraicClosureInProof)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (schemeInProof_12 A) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : schemeInProof_12 A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = specInProof_4 (RingHom.id algebraicClosureInProof) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (specIdentity_12 algebraicClosureInProof).symm⟩
  obtain ⟨P₀, h₀⟩ :=
    sIdentity_85 (ringHomEqAlgebraMap_2 K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ fromBlocksInProof_5 (P - P₀) = pointFractionRing _ (ringHomEqAlgebraMap_2 K) P :=
    fun P => by
    rw [reassoc_of% h₀, fromBlocksEqAdd, ringHomEqP_5, add_sub_cancel]
  let R₀ : AlgebraMapCarrier B := additiveOfMul_2 (overSpecOver t (ringHomEqAlgebraMap_2 F) s hs ≫ r)
  let C : (schemeInProof_12 A).OpenCover := Scheme.Cover.mkOfCovers (AlgebraMapCarrier A) (fun _ => U)
    (fun P => U.ι ≫ fromBlocksInProof_5 (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, z1Impl, z2Impl⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ fromBlocksInProof_5 (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := sIdentity_85 (ringHomEqAlgebraMap_2 K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : schemeInProof_12 A ⟶ _) z z2Impl).trans
          (specIdentity_12 algebraicClosureInProof).symm)
      refine z1Impl (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint algebraicClosureInProof), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ z1Impl z2Impl using fun P : AlgebraMapCarrier A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ fromBlocksInProof_5 (P - P₀) = pointFractionRing e rfl Q ∧ ζ ≫ (r * overSpec_14 t (φ P - R₀)).left =
        (f Q + f (AdditiveOverSpecCarrier_2.toFunAdditive A e rfl P₀) - AdditiveOverSpecCarrier_2.toFunAdditive B e rfl R₀).specInProof_2 by
    obtain ⟨σ, hσ⟩ := i3Impl (pointFractionRing e rfl Q ≫ fromBlocksInProof_5 (P₀ - P)) inferInstance
    refine ⟨specInProof_4 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, fromBlocksIdentity_23 (by
        abel), Category.comp_id], ?_⟩
    rw [fromBlocksEqAdd] at hσ
    refine (overSpecEqSpec (c := e) (by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, pullbackEqSpec_2]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ n2Impl).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ :=
    existsGlueMorphismsIsReducedOfIsOpen C (fun P => (r * overSpec_14 t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ specInProof_4 (algebraMap F algebraicClosureInProof)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ fromBlocksInProof_5 _) ≫ _
      rw [Category.assoc, Category.assoc, fromBlocksEqPullback_assoc])) ζ z1Impl z2Impl
  refine ⟨G, g1, fun P q q1Impl q2Impl => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ fromBlocksInProof_5 (P - P₀) := (pullback.hom_ext (by rw [q1Impl, pullbackEqSpec])
    (by rw [q2Impl, pullbackEqSpec_2, specIdentity_12])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (overSpecEqSpec hs (ringHomEqAlgebraMap_2 F) r
    (Q := R₀) rfl _).symm
  rw [ringHomEqP_5, add_sub_cancel]
  rfl

end

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K F M M' : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e}
  {j' : FinInProof (Fin g') →+ algebraMapAlgebraicClosure B e} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {Y : AddMonoidEndSubmoduleAltData M' e ε (Fin g')}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {π' : ExplicitBoundsCarrier (Fin g') →+ AlgebraMapCarrier B}

theorem valueEqZero_453 {φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B}
    (k : PullbackSpecCondition φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraicClosureInProof →+* ℂ := (IsAlgClosed.lift : algebraicClosureInProof →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := etaleChartSec K A
  obtain ⟨b⟩ := etaleChartSec F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K algebraicClosureInProof))
  obtain ⟨v, hvImpl⟩ := b.exp (e.comp (algebraMap F algebraicClosureInProof))
  obtain ⟨J, hJImpl⟩ := existsMatrixAlgebraicClosure k a b
  replace hJImpl := hJImpl e _ _ rfl rfl u v hu hvImpl
  have d := (explicitBoundsAbelianVariety_3 _ _ _ _ _ _ hvImpl).1
  have l := lEqZero_3 (explicitBoundsAbelianVariety_3 _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ :=
        pIdentity_6
        (isAlgebraicAlgebraicClosure explicitBoundsAbelianVariety) rfl m₀.ne' q
      rw [mulVecLin_apply, ← hJImpl, ← hP, explicitBoundsAbelianVarietyEq, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, injectiveInProof_10 A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => injectiveInProof_10 B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (AdditiveOverSpecCarrier_2.toFunAdditive A e rfl P)
  rw [← explicitBoundsAbelianVarietyEq k rfl rfl, ← hx, hJImpl, ← mulVecLin_apply, l]
  simp

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

end
