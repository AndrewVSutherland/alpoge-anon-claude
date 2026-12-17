import P.EffectiveAbelianVarieties.ComplexUniformization.RelativeInequalityAt
import P.EffectiveAbelianVarieties.ComplexUniformization.IsIntegralAdjoin

namespace ChartsAndUniformization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AlgebraicNumberSetting AllData HomogeneousLocalization
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} (j : Spec (.of S) ⟶ Y)
  [IsOpenImmersion j]

noncomputable def schemeSpecIso_2 : S →+* Γ(Y, j ''ᵁ ⊤) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ (j.appIso ⊤).inv).hom

theorem surjectiveInProof_21 : Function.Surjective (schemeSpecIso_2 j) :=
  (ConcreteCategory.bijective_of_isIso _).2

theorem specMapIdentity_8 (φ : S →+* R) : ⊤ ≤ (specMapImpl φ ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤) ∧
    ∀ a, ev (specMapImpl φ ≫ j) (j ''ᵁ ⊤) (schemeSpecIso_2 j a) = φ a := by
  have h : ⊤ ≤ j ⁻¹ᵁ (j ''ᵁ ⊤) := (j.preimage_image_eq ⊤).ge
  have h' : ⊤ ≤ (specMapImpl φ ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤) := fun x _ => h (Set.mem_univ (specMapImpl φ x))
  refine ⟨h', fun a => ?_⟩
  rw [ev, dif_pos h', ← Scheme.Hom.appLE_comp_appLE (specMapImpl φ) j _ ⊤ ⊤ h le_rfl]
  refine (congrArg (fun f => f.hom (j.appLE _ ⊤ h (schemeSpecIso_2 j a)))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))).trans ?_
  rw [← Scheme.Hom.appIso_hom']
  simp [schemeSpecIso_2]

theorem pEqSpecMap {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ (j ''ᵁ ⊤)) :
    ∃ φ : S →+* R, P = specMapImpl φ ≫ j := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j P (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, -, e⟩ := h (Set.mem_univ x)
    exact ⟨y, e⟩))
  exact ⟨φ.hom, (IsOpenImmersion.lift_fac j P _).symm.trans (congrArg (· ≫ j) hφ.symm)⟩

theorem basicOpenEqPrimeSpectrum (a : S) : Y.basicOpen (schemeSpecIso_2 j a) = j ''ᵁ PrimeSpectrum.basicOpen a := by
  rw [← basicOpen_eq_of_affine (R := .of S), Scheme.image_basicOpen]
  rfl

theorem evalIdentity_49 {ι : Type} {Q : MvPolynomial ι S} {l : ℕ} (h : Q.IsHomogeneous l) (e : S →+* R)
    (c : R) (v : ι → R) : eval₂ e (c • v) Q = c ^ l * eval₂ e v Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hd]
  ring

end

theorem geometricallyIntegral_4 {F : Type} [Field F] {V Y : Scheme.{0}} (v : V ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsOpenImmersion v] [Nonempty V] [GeometricallyIntegral s] : GeometricallyIntegral (v ≫ s) := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : IsIntegral (pullback s y) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral K y
  have : Surjective y := ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective a := MorphismProperty.of_isPullback h.flip ‹_›
  have : Nonempty Z := a.surjective.nonempty
  exact isIntegral_of_isOpenImmersion (h.isoPullback.hom ≫
    (pullbackRightPullbackFstIso s y v).inv ≫ pullback.snd v (pullback.fst s y))

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]

theorem algebraMapIdentity_400 {f : A} (hf : f ∈ 𝒜 1) (n : ℕ) (a : A) (ha) :
    algebraMap A (Localization.Away f) f ^ n *
      algebraMap _ (Localization.Away f) (Away.mk 𝒜 hf n a ha) = algebraMap A _ a := by
  rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk', ← map_pow]
  exact IsLocalization.mk'_spec' _ a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)

noncomputable def awayInProof_7 (f : A) : K →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 _).comp (algebraMap K (𝒜 0))

theorem algebraMapIdentity_427 (f : A) : (algebraMap _ (Localization.Away f)).comp (awayInProof_7 𝒜 f) =
    (algebraMap A _).comp (algebraMap K A) :=
  RingHom.ext fun _ => Localization.mk_one_eq_algebraMap _

noncomputable def overSpec_10 : Over (Spec (.of K)) :=
  Over.mk (Proj.toSpecZero 𝒜 ≫ specMapImpl (algebraMap K (𝒜 0)))

section
variable {𝒜} {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)

noncomputable def specAway : Spec (.of (Away 𝒜 f)) ⟶ (overSpec_10 𝒜).left := Proj.awayι 𝒜 f hf hm

instance : IsOpenImmersion (specAway hf hm) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 f hf hm))

theorem specAwayEqProj : specAway hf hm ''ᵁ ⊤ = Proj.basicOpen 𝒜 f :=
  (Scheme.Hom.image_top_eq_opensRange _).trans (Proj.opensRange_awayι 𝒜 f hf hm)

theorem specAwayEqSpecMap : specAway hf hm ≫ (overSpec_10 𝒜).hom = specMapImpl (awayInProof_7 𝒜 f) :=
  (Proj.awayι_toSpecZero_assoc 𝒜 f hf hm _).trans (Spec.map_comp _ _).symm

theorem specMapIdentity_11 {R : Type} [CommRing R] {g x : A} {n : ℕ} (hg : g ∈ 𝒜 n) (hx : x = f * g)
    (h : x ∈ 𝒜 (m + n)) (h' : 0 < m + n) (φ : Away 𝒜 x →+* R) :
    specMapImpl (φ.comp (awayMap 𝒜 hg hx)) ≫ specAway hf hm = specMapImpl φ ≫ specAway h h' := by
  rw [specMapImpl, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg _ (Proj.SpecMap_awayMap_awayι 𝒜 hf hm hg hx)

theorem awayEqSpecAway {R : Type} [CommRing R] {e : K →+* R} {P : spec e ⟶ overSpec_10 𝒜}
    (h : ⊤ ≤ P.left ⁻¹ᵁ (specAway hf hm ''ᵁ ⊤)) : ∃ φ : Away 𝒜 f →+* R, φ.comp (awayInProof_7 𝒜 f) = e ∧
      ∀ a, ev P.left (specAway hf hm ''ᵁ ⊤) (schemeSpecIso_2 _ a) = φ a := by
  obtain ⟨φ, hφ⟩ := pEqSpecMap _ h
  refine ⟨φ, congrArg CommRingCat.Hom.hom (Spec.map_injective (Eq.trans ?_ (Over.w P))),
    fun a => hφ ▸ (specMapIdentity_8 _ φ).2 a⟩
  refine Eq.trans ?_ (congrArg (· ≫ (overSpec_10 𝒜).hom) hφ.symm)
  rw [Category.assoc, specAwayEqSpecMap, ← Spec.map_comp]
  rfl

end

theorem geometricallyIntegralOverSpec [IsDomain A] [GeometricallyIntegral (specMapImpl (algebraMap K A))] {f : A}
    (hf : f ∈ 𝒜 1) (pairIdentity : f ≠ 0) : GeometricallyIntegral (overSpec_10 𝒜).hom := by
  have inj : ∀ g : A, Function.Injective (algebraMap (Away 𝒜 g) (Localization.Away g)) :=
    fun g => val_injective _
  have : AlgebraicGeometry.IsReduced (overSpec_10 𝒜).left := by
    have : ∀ i, IsReduced ((Proj.affineOpenCover 𝒜).openCover.X i) := fun i =>
      have := isReduced_of_injective _ (inj i.2.1)
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Away 𝒜 i.2.1))))
    exact IsReduced.of_openCover _ (Proj.affineOpenCover 𝒜).openCover
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors pairIdentity)
  have : IsDominant (specMapImpl (algebraMap (Away 𝒜 f) (Localization.Away f))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (inj f)).trans_le bot_le)⟩
  have : IsDominant (specAway hf one_pos) := by
    let η : ProjectiveSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot, fun h => pairIdentity (h (show f ∈
      HomogeneousIdeal.irrelevant 𝒜 from DirectSum.decompose_of_mem_ne 𝒜 hf one_ne_zero))⟩
    refine ⟨fun x => closure_mono (s := {η}) (Set.singleton_subset_iff.2 ?_)
      ((ProjectiveSpectrum.le_iff_mem_closure 𝒜 η x).1 (bot_le (a := x.asHomogeneousIdeal)))⟩
    exact (Proj.opensRange_awayι 𝒜 f hf one_pos).ge (show η ∈ Proj.basicOpen 𝒜 f from pairIdentity)
  let u := specMapImpl (algebraMap (Away 𝒜 f) (Localization.Away f)) ≫ specAway hf one_pos
  have : QuasiSeparatedSpace (overSpec_10 𝒜).left := inferInstanceAs (QuasiSeparatedSpace (Proj 𝒜))
  have := IsSchemeTheoreticallyDominant.of_isDominant u
  have : GeometricallyIntegral (u ≫ (overSpec_10 𝒜).hom) := by
    rw [Category.assoc, specAwayEqSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, algebraMapIdentity_427,
      CommRingCat.ofHom_comp, Spec.map_comp]
    exact geometricallyIntegral_4 _ _
  exact IsReducedIsPreirreducibleUnivTheory.isIntegralAdjoin_8 u _

variable {𝒜} {π : MvPolynomial ι K →ₐ[K] A}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι K, p.IsHomogeneous n ∧ π p = a)
include h

omit [GradedAlgebra 𝒜] in
theorem isHomogeneousXMem (i : ι) : π (X i) ∈ 𝒜 1 := (h _ _).2 ⟨_, isHomogeneous_X K i, rfl⟩

theorem evalEqAway (j : ι) {p : MvPolynomial ι K} {n : ℕ} (hp : p.IsHomogeneous n) (ha) :
    eval₂ (awayInProof_7 𝒜 _) (fun i => Away.isLocalizationElem (isHomogeneousXMem h j) (isHomogeneousXMem h i)) p =
      Away.mk 𝒜 (isHomogeneousXMem h j) n (π p) ha := by
  refine val_injective _ ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π (X j)))
    (π (X j))).pow n |>.mul_left_cancel ?_)
  refine Eq.trans ?_ (algebraMapIdentity_400 𝒜 (isHomogeneousXMem h j) n _ ha).symm
  rw [← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left, ← evalIdentity_49 hp, algebraMapIdentity_427,
    show π p = eval₂ (algebraMap K A) (π ∘ X) p from AlgHom.congr_fun (aeval_unique π) p,
    eval₂_comp_left]
  congr 1
  funext i
  exact (algebraMapIdentity_400 𝒜 (isHomogeneousXMem h j) 1 (π (X i) ^ 1) _).trans (congrArg _ (pow_one _)) |>
    (congrArg (· * _) (pow_one _).symm).trans

theorem isProperOverSpec [Finite ι] (hπ : Function.Surjective π) : IsProper (overSpec_10 𝒜).hom := by
  have : Algebra.FiniteType K A := .of_surjective π hπ
  have : IsScalarTower K (𝒜 0) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) A := .of_restrictScalars_finiteType K _ _
  have : IsClosedImmersion (specMapImpl (algebraMap K (𝒜 0))) :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨p, hp, e⟩ := (h _ _).1 a.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨_, Subtype.ext ((π.commutes _).symm.trans ((congrArg π hp.symm).trans e))⟩
  have : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  exact inferInstanceAs (IsProper (Proj.toSpecZero 𝒜 ≫ _))

noncomputable def overSpec_9 (hπ : Function.Surjective π) : OverSpecOpensData (overSpec_10 𝒜) ι where
  U j := specAway (isHomogeneousXMem h j) one_pos ''ᵁ ⊤
  t j i := schemeSpecIso_2 _ (Away.isLocalizationElem (isHomogeneousXMem h j) (isHomogeneousXMem h i))
  existsDifferentiableOnMetric j := (isAffineOpen_top _).image_of_isOpenImmersion _
  cover := by
    simp only [specAwayEqProj]
    refine Proj.iSup_basicOpen_eq_top' 𝒜 _ (fun i => ⟨1, isHomogeneousXMem h i⟩) (eq_top_iff.2 fun a _ => ?_)
    obtain ⟨p, rfl⟩ := hπ a
    induction p using MvPolynomial.induction_on with
    | C a => exact (π.commutes a).symm ▸ Subalgebra.algebraMap_mem _ (algebraMap K (𝒜 0) a)
    | add p q hp hq => exact map_add π p q ▸ add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact map_mul π p _ ▸ mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)
  one j := by
    rw [← map_one (schemeSpecIso_2 _)]
    exact congrArg _ (val_injective _ ((Localization.mk_self
      (⟨_, 1, rfl⟩ : Submonoid.powers (π (X j)))).trans val_one.symm))
  inf i j := by
    refine Eq.trans ?_ (basicOpenEqPrimeSpectrum _ _).symm
    rw [← Proj.awayι_preimage_basicOpen 𝒜 _ one_pos _ one_pos, specAwayEqProj (isHomogeneousXMem h i),
      Scheme.Hom.image_top_eq_opensRange]
    exact (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).symm
  mul R _ P i j k hi hj := by
    have m := SetLike.mul_mem_graded (isHomogeneousXMem h j) (isHomogeneousXMem h i)
    obtain ⟨φ, rfl⟩ := pEqSpecMap (specAway m two_pos) (P := P) (by
      rw [specAwayEqProj] at hi hj ⊢
      rw [Proj.basicOpen_mul]
      exact fun x hx => ⟨hj hx, hi hx⟩)
    have k₁ := (specMapIdentity_8 (specAway (isHomogeneousXMem h j) one_pos) (φ.comp (awayMap 𝒜 (isHomogeneousXMem h i) rfl))).2
    have k₂ := (specMapIdentity_8 (specAway (isHomogeneousXMem h i) one_pos)
      (φ.comp (awayMap 𝒜 (isHomogeneousXMem h j) (mul_comm _ _)))).2
    rw [specMapIdentity_11 _ _ _ _ m two_pos] at k₁ k₂
    refine (k₁ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (k₁ _) (k₂ _)).symm)
    simp only [RingHom.comp_apply, ← map_mul φ, awayMap_mk]
    refine congrArg _ (val_injective _ ?_)
    simp only [val_mul, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  gen j s := by
    obtain ⟨z, rfl⟩ := surjectiveInProof_21 _ s
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (isHomogeneousXMem h j) z
    obtain ⟨p, hp, rfl⟩ := (h n a).1 (by simpa using ha)
    refine ⟨p, fun R _ e P hP => ?_⟩
    obtain ⟨φ, rfl, k⟩ := awayEqSpecAway _ _ hP
    refine (k _).trans ?_
    rw [← evalEqAway h j hp, eval₂_comp_left]
    exact congrArg (eval₂ _ · p) (funext fun i => (k _).symm)

theorem evalEqZero_65 (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) {R : Type} [CommRing R] (e : K →+* R)
    {y : ι → R} (hy : ∃ j, IsUnit (y j)) : (∃ P : spec e ⟶ overSpec_10 𝒜, (overSpec_9 h hπ).IsHomogeneousCoordsOf P.left y) ↔
      ∀ (p : MvPolynomial ι K) d, p.IsHomogeneous d → π p = 0 → eval₂ e y p = 0 := by
  constructor
  · rintro ⟨P, j, hP, -, e1⟩ p d hp h0
    obtain ⟨φ, rfl, k⟩ := awayEqSpecAway _ _ hP
    rw [show y = y j • φ ∘ fun i => Away.isLocalizationElem (isHomogeneousXMem h j) (isHomogeneousXMem h i) from
      funext fun i => (e1 i).trans (congrArg _ (k _)), evalIdentity_49 hp, ← eval₂_comp_left,
      evalEqAway h j hp (h0 ▸ zero_mem _), show Away.mk _ _ _ _ _ = 0 from val_injective _ (by
        simp [h0, Localization.mk_zero]), map_zero, mul_zero]
  · intro H
    obtain ⟨j, hj⟩ := hy
    let ψ : A →+* R := π.toRingHom.liftOfSurjective hπ ⟨eval₂Hom e y, fun p hp => by
      rw [RingHom.mem_ker, ← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun n _ => H _ n (homogeneousComponent_isHomogeneous n p) (hk p n hp)⟩
    have hψ : ∀ p, ψ (π p) = eval₂ e y p := RingHom.liftOfSurjective_comp_apply _ _ _
    have u : IsUnit (ψ (π (X j))) := by rwa [hψ, eval₂_X]
    let l := IsLocalization.Away.lift (S := Localization.Away (π (X j))) _ u
    let φ := l.comp (algebraMap (Away 𝒜 (π (X j))) _)
    have k := specMapIdentity_8 (specAway (isHomogeneousXMem h j) one_pos) φ
    refine ⟨Over.homMk (specMapImpl φ ≫ specAway (isHomogeneousXMem h j) one_pos) ?_, j, k.1, hj,
      fun i => Eq.trans ?_ (congrArg _ (k.2 _).symm)⟩
    · refine (Category.assoc _ _ _).trans ?_
      rw [specAwayEqSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc, algebraMapIdentity_427,
        ← RingHom.comp_assoc, IsLocalization.Away.lift_comp]
      exact congrArg specMapImpl (RingHom.ext fun a =>
        (congrArg ψ (π.commutes a).symm).trans ((hψ _).trans (eval₂_C _ _ _)))
    · have := congrArg l (algebraMapIdentity_400 𝒜 (isHomogeneousXMem h j) 1 (π (X i) ^ 1) (by simpa using isHomogeneousXMem h i))
      simp only [map_mul, pow_one, l, IsLocalization.Away.lift_eq, hψ, eval₂_X] at this
      simpa [φ, l, Away.isLocalizationElem] using this.symm

end ChartsAndUniformization
