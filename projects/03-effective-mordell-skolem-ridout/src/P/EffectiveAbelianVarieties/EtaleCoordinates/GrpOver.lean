import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.GMembership
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AMemRange
import P.EffectiveAbelianVarieties.ComplexTori.KerDim
import P.EffectiveAbelianVarieties.EtaleCoordinates.PIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.AMemRange

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaConstants.repEqZero

variable {K F M M' : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ EncArrTopEncData A e}
  {j' : V (Fin g') →+ EncArrTopEncData B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {π' : ZmultiplesCarrier (Fin g') →+ AllData.MatrixMvPolynomialMatrixZeroLocus B}
section
open Limits R1Impl MonObj

theorem yEqSpecMap {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z) {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = specMapImpl w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by rw [specMapImpl, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem aEqB_136 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : specMapImpl a = specMapImpl b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem epiSpecMap {L : Type} [Field L] (i : L →+* ℂ) : Epi (specMapImpl i) := by
  have : Flat (specMapImpl i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (specMapImpl i) := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem specMapEqY {Z : Scheme.{0}} {L : Type} [Field L] (i : L →+* ℂ) (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → specMapImpl (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, specMapImpl i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := yEqSpecMap y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using aMemRange 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, MvPolynomialAlgebraicNumbers.specMapIdentity_2] at this
      exact RingHom.congr_fun (aEqB_136 this) r
  refine ⟨specMapImpl ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ, ?_⟩
  rw [← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2]
  exact congrArg (specMapImpl · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

theorem specMapIdentity_15 {W : Scheme.{0}} [IsIntegral W] (t : W ⟶ Spec (.of AlgebraicNumbers)) [LocallyOfFiniteType t]
    (e : AlgebraicNumbers →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (specMapImpl i ≫ W.fromSpecStalk _) ≫ t = specMapImpl e ∧ IsDominant (specMapImpl i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, specMapImpl (σ : ℂ →+* ℂ) ≫ specMapImpl i ≫ W.fromSpecStalk _ = ξ := by
  have := countableAlgebraicNumbers_2
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of AlgebraicNumbers), ⊤) :=
      (Scheme.ΓSpecIso (.of AlgebraicNumbers)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of AlgebraicNumbers), ⊤)) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := mvPolynomialEqAeval_6 e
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
    exact MvPolynomialAlgebraicNumbers.specMapIdentity_2 (r.comp i₀) a.hom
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
    obtain ⟨σ, hσ⟩ := algebraicNumbersIdentity_3 (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, ← hb]
    exact congrArg (specMapImpl · ≫ _) (RingHom.ext (g := b.hom) hσ)

theorem existsGlueMorphismsIsReducedOfIsOpen_2 {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (C : W.OpenCover)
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

def coeffEqSupport {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgebraicNumbers)) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) :
    Over.mk (t ≫ specMapImpl (algebraMap K AlgebraicNumbers)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K AlgebraicNumbers)) ≫ P.hom

theorem mulEqXIdentity {T : Scheme.{0}} {t : T ⟶ Spec (.of AlgebraicNumbers)} {R : Type} [CommRing R] {c : AlgebraicNumbers →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMapImpl c) {a} (ha : c.comp (algebraMap K AlgebraicNumbers) = a)
    (x : Over.mk (t ≫ specMapImpl (algebraMap K AlgebraicNumbers)) ⟶ A.X) {Q : Pt A a} (h : s ≫ x.left = Q.xIdentity_2)
    (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) : s ≫ (x * coeffEqSupport t P).left = (Q + Pt.map A c ha P).xIdentity_2 := by
  have := MonObj.comp_mul (elimBound_3 t ha s hs) x (coeffEqSupport t P)
  rw [show elimBound_3 t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show elimBound_3 t ha s hs ≫ coeffEqSupport t P = (Pt.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.xIdentity_2).symm.trans (congrArg (· ≫ P.xIdentity_2) hs))] at this
  exact congrArg CommaMorphism.left this

theorem ringHomEqP_4 (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) : Pt.map A (RingHom.id AlgebraicNumbers) (ringHomEqAlgebraMap K) P = P :=
  Pt.ext ((congrArg (· ≫ P.xIdentity_2) (specMapIdentity_5 AlgebraicNumbers)).trans (Category.id_comp _))

def grpOver_6 (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) : grpOver A ⟶ grpOver A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * coeffEqSupport (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem grpOverEqPullback (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) : grpOver_6 P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem grpOverEqAdd_2 {R : Type} [CommRing R] {c : AlgebraicNumbers →+* R} {a}
    (ha : c.comp (algebraMap K AlgebraicNumbers) = a) (Q : Pt A a) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) :
    freeAlgebraLePow c ha Q ≫ grpOver_6 P = freeAlgebraLePow c ha (Q + Pt.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, grpOver_6, pullback.lift_fst, pullbackEqXIdentity]
      exact mulEqXIdentity (pullbackEqSpecMap _ _ _) ha _ (pullbackEqXIdentity _ _ _) P)
  (by rw [Category.assoc, grpOverEqPullback, pullbackEqSpecMap, pullbackEqSpecMap])

theorem grpOverIdentity_36 {P Q : AllData.MatrixMvPolynomialMatrixZeroLocus A} (h : P + Q = 0) : grpOver_6 P ≫ grpOver_6 Q = 𝟙 _ := pullback.hom_ext
  (mvPolynomialIdentity_66 (by simp only [Category.assoc, pullback.condition, grpOverEqPullback_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, grpOverEqAdd_2_assoc, grpOverEqAdd_2_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, grpOverEqPullback, grpOverEqPullback, Category.id_comp])

instance (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) : IsIso (grpOver_6 P) :=
  ⟨grpOver_6 (-P), grpOverIdentity_36 (add_neg_cancel P), grpOverIdentity_36 (neg_add_cancel P)⟩

theorem sIdentity_57 {R : Type} [CommRing R] {c : AlgebraicNumbers →+* R} {a} (ha : c.comp (algebraMap K AlgebraicNumbers) = a)
    {s : Spec (.of R) ⟶ grpOver A} (hs : s ≫ pullback.snd _ _ = specMapImpl c) : ∃ Q, s = freeAlgebraLePow c ha Q :=
  ⟨overHomMk (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, MvPolynomialAlgebraicNumbers.specMapIdentity_2, ha]),
    pullback.hom_ext (by rw [pullbackEqXIdentity]; rfl) (by rw [pullbackEqSpecMap, hs])⟩

theorem isAlgebraicAdjoin_2 (f : EncArrTopEncData A e →+ EncArrTopEncData B e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (cjImpl A (fun z _ => k z) Q) = cjImpl B (fun z _ => k z) (f Q)) :
    ∃ φ : AllData.MatrixMvPolynomialMatrixZeroLocus A →+ AllData.MatrixMvPolynomialMatrixZeroLocus B, CommuteSubmoduleCompletionData φ ∧ ∀ P, Pt.map B e rfl (φ P) = f (Pt.map A e rfl P) := by
  have := epiSpecMap e
  choose φ hφ using fun P : AllData.MatrixMvPolynomialMatrixZeroLocus A => show ∃ R, Pt.map B e rfl R = f (Pt.map A e rfl P) by
    obtain ⟨y, hy⟩ := specMapEqY e (f (Pt.map A e rfl P)).xIdentity_2 fun σ k => congrArg Pt.xIdentity_2
      ((h σ k _).symm.trans (congrArg f (subgroupRingAut.hIdentity_2 (RingHom.ext k) _ _ rfl P)))
    exact ⟨overHomMk y (by rw [← cancel_epi (specMapImpl e), reassoc_of% hy, MvPolynomialAlgebraicNumbers.xIdentityEqSpecMap, MvPolynomialAlgebraicNumbers.specMapIdentity_2]),
      Pt.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => injectiveInProof_3 B e rfl (by simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, i1Impl, i2Impl, i3Impl⟩ := specMapIdentity_15 (pullback.snd _ _ : grpOver A ⟶ _) e
  obtain ⟨Q, hQ⟩ := sIdentity_57 rfl i1Impl
  have mv : ∀ (σ : RingAut ℂ) R, specMapImpl (σ : ℂ →+* ℂ) ≫ freeAlgebraLePow e rfl Q = freeAlgebraLePow e rfl R →
      specMapImpl (σ : ℂ →+* ℂ) ≫ (f Q).xIdentity_2 = (f R).xIdentity_2 := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, pullbackEqSpecMap, pullbackEqXIdentity, MvPolynomialAlgebraicNumbers.specMapIdentity_2] at k k'
    exact congrArg Pt.xIdentity_2 ((h σ (RingHom.congr_fun (aEqB_136 k)) Q).symm.trans (congrArg f (Pt.ext k')))
  obtain ⟨y, hy⟩ := specMapEqY i (f Q).xIdentity_2 fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, RingHom.ext (f := RingHom.comp _ i) k])
  have := epiSpecMap i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : grpOver A ⟶ _) ≫ specMapImpl (algebraMap F AlgebraicNumbers)) B.X.hom (x := genericPoint _) y
    ((cancel_epi (specMapImpl i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, MvPolynomialAlgebraicNumbers.xIdentityEqSpecMap, ← MvPolynomialAlgebraicNumbers.specMapIdentity_2, ← i1Impl, Category.assoc, Category.assoc])))
  obtain ⟨ξ, n1, n2Impl⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = freeAlgebraLePow e rfl Q ∧ ξ ≫ ρ = (f Q).xIdentity_2 :=
    ⟨specMapImpl i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at i2Impl i3Impl
  let t := U.ι ≫ (pullback.snd _ _ : grpOver A ⟶ _)
  let r : Over.mk (t ≫ specMapImpl (algebraMap F AlgebraicNumbers)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (grpOver A) := LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : grpOver A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = specMapImpl (RingHom.id AlgebraicNumbers) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (specMapIdentity_5 AlgebraicNumbers).symm⟩
  obtain ⟨P₀, h₀⟩ := sIdentity_57 (ringHomEqAlgebraMap K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ grpOver_6 (P - P₀) = freeAlgebraLePow _ (ringHomEqAlgebraMap K) P := fun P => by
    rw [reassoc_of% h₀, grpOverEqAdd_2, ringHomEqP_4, add_sub_cancel]
  let R₀ : AllData.MatrixMvPolynomialMatrixZeroLocus B := additiveOfMul (elimBound_3 t (ringHomEqAlgebraMap F) s hs ≫ r)
  let C : (grpOver A).OpenCover := Scheme.Cover.mkOfCovers (AllData.MatrixMvPolynomialMatrixZeroLocus A) (fun _ => U)
    (fun P => U.ι ≫ grpOver_6 (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, z1Impl, z2Impl⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ grpOver_6 (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := sIdentity_57 (ringHomEqAlgebraMap K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : grpOver A ⟶ _) z z2Impl).trans (specMapIdentity_5 AlgebraicNumbers).symm)
      refine z1Impl (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint AlgebraicNumbers), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ z1Impl z2Impl using fun P : AllData.MatrixMvPolynomialMatrixZeroLocus A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ grpOver_6 (P - P₀) = freeAlgebraLePow e rfl Q ∧ ζ ≫ (r * coeffEqSupport t (φ P - R₀)).left =
        (f Q + f (Pt.map A e rfl P₀) - Pt.map B e rfl R₀).xIdentity_2 by
    obtain ⟨σ, hσ⟩ := i3Impl (freeAlgebraLePow e rfl Q ≫ grpOver_6 (P₀ - P)) inferInstance
    refine ⟨specMapImpl (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, grpOverIdentity_36 (by abel), Category.comp_id], ?_⟩
    rw [grpOverEqAdd_2] at hσ
    refine (mulEqXIdentity (c := e) (by rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, pullbackEqSpecMap]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ n2Impl).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ := existsGlueMorphismsIsReducedOfIsOpen_2 C (fun P => (r * coeffEqSupport t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ specMapImpl (algebraMap F AlgebraicNumbers)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ grpOver_6 _) ≫ _
      rw [Category.assoc, Category.assoc, grpOverEqPullback_assoc])) ζ z1Impl z2Impl
  refine ⟨G, g1, fun P q q1Impl q2Impl => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ grpOver_6 (P - P₀) := (pullback.hom_ext (by rw [q1Impl, pullbackEqXIdentity])
    (by rw [q2Impl, pullbackEqSpecMap, specMapIdentity_5])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (mulEqXIdentity hs (ringHomEqAlgebraMap F) r (Q := R₀) rfl _).symm
  rw [ringHomEqP_4, add_sub_cancel]
  rfl

end

end ThetaConstants.repEqZero

end
