import P.EffectiveAbelianVarieties.AnalyticCones.ValuationLePow
import P.EffectiveAbelianVarieties.AnalyticCones.HasMapToMul
import P.EffectiveAbelianVarieties.ComplexUniformization.OpensScheme

namespace AllData.hSubmoduleZModEqLeAddLeft

open AlgebraicNumberSetting Filter Topology CategoryTheory AlgebraicGeometry MulLeProductMapTheory OpenPartialHomeomorphClosedPointTheory MonObj
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {V : Y.Opens}

theorem depEqEval {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ V) (w : R →+* S) :
    ⊤ ≤ (aevalIdentity_2 w ≫ P) ⁻¹ᵁ V ∧ ∀ s, ev (aevalIdentity_2 w ≫ P) V s = w (ev P V s) := by
  have h' : ⊤ ≤ (aevalIdentity_2 w ≫ P) ⁻¹ᵁ V := fun x _ => h (Set.mem_univ (aevalIdentity_2 w x))
  refine ⟨h', fun s => ?_⟩
  rw [ev, ev, dif_pos h, dif_pos h', ← Scheme.Hom.appLE_comp_appLE (aevalIdentity_2 w) P V ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE V ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem topLeRange (j₀ : Spec (.of S) ⟶ Y) [IsOpenImmersion j₀] : ∃ U : Y.Opens, ⊤ ≤ j₀ ⁻¹ᵁ U ∧
    (∀ a, ∃ s, ev j₀ U s = a) ∧ ∀ x ∈ U, x ∈ Set.range j₀ := by
  have h : ⊤ ≤ j₀ ⁻¹ᵁ (j₀ ''ᵁ ⊤) := (j₀.preimage_image_eq ⊤).ge
  refine ⟨j₀ ''ᵁ ⊤, h, fun a => ⟨(j₀.appIso ⊤).inv ((Scheme.ΓSpecIso (.of S)).inv a), ?_⟩,
    fun _ ⟨y, _, e⟩ => ⟨y, e⟩⟩
  rw [ev, dif_pos h, ← Scheme.Hom.appIso_hom']
  simp

theorem notIsUnitConstantCoeff (h : Spec (.of S) ⟶ Y) {Ω : Type} [Field Ω] {z₀ : S →+* Ω}
    (h0 : ⊤ ≤ (aevalIdentity_2 z₀ ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) : ∃ f g : S, z₀ f ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] (z : S →+* Ω'), z f ≠ 0 →
        ⊤ ≤ (aevalIdentity_2 z ≫ h) ⁻¹ᵁ V ∧ ev (aevalIdentity_2 z ≫ h) V s = z g / z f := by
  obtain ⟨f, h1, h2⟩ := qMemV_3 (V.2.preimage h.continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω)) (h0 (Set.mem_univ _))
  have h3 : ⊤ ≤ (aevalIdentity_2 (algebraMap S (Localization.Away f)) ≫ h) ⁻¹ᵁ V := fun x _ => h2 _ fun e =>
    x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f))
  obtain ⟨⟨g, _, k, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers f)
    (ev (aevalIdentity_2 (algebraMap S (Localization.Away f)) ≫ h) V s)
  refine ⟨f ^ (k + 1), g * f, ?_, fun Ω' _ z hz => ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  · replace hz : z f ≠ 0 := fun e => hz (by simp [e])
    have c := IsLocalization.Away.lift_comp (S := Localization.Away f) f (g := z) hz.isUnit
    obtain ⟨h4, h5⟩ := depEqEval h3 (IsLocalization.Away.lift f hz.isUnit)
    rw [← Category.assoc, ← aevalIdentityIdentity_19, c] at h4 h5
    refine ⟨h4, ?_⟩
    have := congrArg (IsLocalization.Away.lift f hz.isUnit) e
    simp only [map_mul, IsLocalization.Away.lift_eq, map_pow] at this
    rw [h5, map_mul, map_pow, ← this, _root_.mul_assoc, ← pow_succ, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]

variable {F E : Type} [Field F] [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

theorem differentiableAtGt_13 {a b : E → ℂ} (ha : DifferentiableAt ℂ a 0) (hb : DifferentiableAt ℂ b 0)
    (h : b 0 ≠ 0) : DifferentiableAt ℂ (fun x => a x / b x) 0 := by
  simpa only [div_eq_mul_inv] using ha.fun_mul (hb.fun_inv h)

theorem topLeAevalIdentity (h : Spec (.of S) ⟶ Y) {Z : E → S →+* ℂ}
    (hZImpl : ∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) (h0 : ⊤ ≤ (aevalIdentity_2 (Z 0) ≫ h) ⁻¹ᵁ V)
    (s : Γ(Y, V)) : (∀ᶠ x in 𝓝 0, ⊤ ≤ (aevalIdentity_2 (Z x) ≫ h) ⁻¹ᵁ V) ∧
      DifferentiableAt ℂ (fun x => ev (aevalIdentity_2 (Z x) ≫ h) V s) 0 := by
  obtain ⟨f, g, h1, h2⟩ := notIsUnitConstantCoeff h h0 s
  have := (hZImpl f).continuousAt.eventually_ne h1
  exact ⟨this.mono fun x hx => (h2 ℂ _ hx).1, (differentiableAtGt_13 (hZImpl g) (hZImpl f) h1).congr_of_eventuallyEq
    (this.mono fun x hx => (h2 ℂ _ hx).2)⟩

theorem ringHomBound_2 {o : S →+* F} {i : F →+* S} {t : Fin n → S} (H : ∀ a, BotStepLinesCases o i t a 0 0)
    (h : Spec (.of S) ⟶ Y) (h0 : ⊤ ≤ (aevalIdentity_2 o ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) :
    ∃ c : Fin n → F, ∀ (e : F →+* ℂ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Z : E → S →+* ℂ), Z 0 = e.comp o → (∀ x q, Z x (i q) = e q) →
      (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) →
      fderiv ℂ (fun x => ev (aevalIdentity_2 (Z x) ≫ h) V s) 0 =
        ∑ l, e (c l) • fderiv ℂ (fun x => Z x (t l)) 0 := by
  obtain ⟨f, g, h1, h2⟩ := notIsUnitConstantCoeff h h0 s
  obtain ⟨c, hc⟩ := H f
  obtain ⟨c', hc'⟩ := H g
  refine ⟨(o f)⁻¹ • (c' - (o g / o f) • c), fun e E _ _ Z z0 z1Impl z2Impl => ?_⟩
  have n0 : Z 0 f ≠ 0 := by rw [z0]; exact (map_ne_zero e).2 h1
  have ne := (z2Impl f).continuousAt.eventually_ne n0
  obtain ⟨D, d1, d2⟩ := fderivIdentity_37 z1Impl z2Impl
  have d := differentiableAtGt_13 (z2Impl g) (z2Impl f) n0
  have k : fderiv ℂ (fun x => Z x g) 0 = fderiv ℂ (fun x => Z x g / Z x f * Z x f) 0 :=
    EventuallyEq.fderiv_eq (ne.mono fun x hx => (div_mul_cancel₀ _ hx).symm)
  rw [z0] at d1
  rw [fderiv_fun_mul d (z2Impl f), ← d2, ← d2, hc e _ D d1, hc' e _ D d1, ← sub_eq_iff_eq_add',
    ← inv_smul_eq_iff₀ n0] at k
  rw [EventuallyEq.fderiv_eq (ne.mono fun x hx => (h2 ℂ _ hx).2), ← k, z0]
  simp only [← d2, map_zero, zero_add, smul_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    map_mul, map_inv₀, map_sub, map_div₀, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, RingHom.comp_apply]

end

variable {F : Type} [Field F] {n : ℕ}

structure Et (A : OverSpecGrpGaloisData F) (n : ℕ) where
  S : Type
  [ring : CommRing S]
  [alg : Algebra F S]
  [algP : Algebra (MvPolynomial (Fin n) F) S]
  [towerImpl : IsScalarTower F (MvPolynomial (Fin n) F) S]
  [etaleLam : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
  θ : overSpec_2 F S ⟶ A.X
  [imm : IsOpenImmersion (natDegreeEqQ θ)]
  o : S →ₐ[F] F
  one : 1 = algebraicIndependentEqZero o ≫ θ
  U : A.X.left.Opens
  le : ⊤ ≤ natDegreeEqQ θ ⁻¹ᵁ U
  sec : ∀ a, ∃ s, ev (natDegreeEqQ θ) U s = a
  mem : ∀ x ∈ U, x ∈ Set.range (natDegreeEqQ θ)

attribute [instance] Et.ring Et.alg Et.algP Et.towerImpl Et.etaleLam Et.imm

theorem existsGrpObjOver (A : OverSpecGrpGaloisData F) : ∃ n, Nonempty (Et A n) := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := pIdentity_12 (1 : overSpec_2 F F ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : natDegreeEqQ θ ≫ A.X.hom = aevalIdentity_2 (algebraMap F R) := Over.w θ
  have h1 : Smooth (aevalIdentity_2 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  have : IsOpenImmersion (natDegreeEqQ (algebraicIndependentEqZero (IsScalarTower.toAlgHom F R (Localization.Away f)) ≫ θ)) :=
    inferInstanceAs (IsOpenImmersion (aevalIdentity_2 (algebraMap R (Localization.Away f)) ≫ natDegreeEqQ θ))
  obtain ⟨U, h2, h3, h4⟩ :=
    topLeRange (natDegreeEqQ (algebraicIndependentEqZero (IsScalarTower.toAlgHom F R (Localization.Away f)) ≫ θ))
  refine ⟨n, ⟨⟨Localization.Away f, algebraicIndependentEqZero (IsScalarTower.toAlgHom F R _) ≫ θ,
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_, U, h2, h3, h4⟩⟩⟩
  rw [hw, ← Category.assoc, ← computableGt_17]
  congr 2
  ext a
  simp

theorem mvPolynomialEqAdjoin (A : OverSpecGrpGaloisData F) {R : Type} [CommRing R] (θ : Spec (.of R) ⟶ A.X.left)
    [IsOpenImmersion θ] (x : Spec (.of R)) : IsDomain R :=
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : Nonempty (Spec (.of R)) := ⟨x⟩
  (affine_isIntegral_iff _).1 (isIntegral_of_isOpenImmersion θ)

section
variable {S : Type} [CommRing S] [Algebra F S] [Algebra (MvPolynomial (Fin n) F) S]
  [IsScalarTower F (MvPolynomial (Fin n) F) S] [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]

theorem trdegEqN_3 [IsDomain S] {f : S} (h : f ≠ 0) :
    Algebra.trdeg F (Localization.Away f) = n := by
  have : FaithfulSMul (MvPolynomial (Fin n) F) S := inferInstance
  have alg : Algebra.IsAlgebraic (MvPolynomial (Fin n) F) S := ⟨fun a => by
    obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
    have hi : ∀ q : Polynomial (MvPolynomial (Fin n) F),
        IsAlgebraic (MvPolynomial (Fin n) F) (Polynomial.aeval P.x q) := fun q =>
      IsIntegral.isAlgebraic (adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩
        (Polynomial.aeval_mem_adjoin_singleton _ _))
    obtain ⟨p, k, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
    rw [← map_pow, mul_comm] at hp
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (by
      rw [map_pow]; exact (P.hasMap.2.pow k).ne_zero)) (hi _) (hp ▸ hi p)⟩
  have pairIdentity : Submonoid.powers f ≤ nonZeroDivisors _ := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_localization pairIdentity
  have : FaithfulSMul S (Localization.Away f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ pairIdentity)
  have := IsLocalization.isAlgebraic (Localization.Away f) (Submonoid.powers f)
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero,
    ← trdeg_add_eq F (MvPolynomial (Fin n) F), trdeg_eq_zero (R := MvPolynomial _ _), add_zero,
    MvPolynomial.trdeg_of_isDomain]
  simp

theorem withBotLeRingKrullDim_2 (o : S →ₐ[F] F) : (n : WithBot ℕ∞) ≤ ringKrullDim S := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin n) F) S
  have := RingHom.ker_isPrime o
  have : ((RingHom.ker o).under (MvPolynomial (Fin n) F)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (o.comp (IsScalarTower.toAlgHom F _ _)).toRingHom
      fun r => ⟨_, (o.comp (IsScalarTower.toAlgHom F _ _)).commutes r⟩
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top (RingHom.ker_ne_top o))
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    ((RingHom.ker o).under (MvPolynomial (Fin n) F)), heightEqS_2]
  exact_mod_cast le_self_add

end

theorem Et.boxIdentity_2 {A : OverSpecGrpGaloisData F} (C : Et A n) {R : Type} [CommRing R]
    (θ : Spec (.of R) ⟶ A.X.left) [IsOpenImmersion θ] (y : Spec (.of R)) :
    ringKrullDim R ≤ n := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have x : Spec (.of C.S) := aevalIdentity_2 C.o.toRingHom (IsLocalRing.closedPoint F)
  have := mvPolynomialEqAdjoin A (natDegreeEqQ C.θ) x
  obtain ⟨a, ha⟩ := existsExpMatrix (θ ≫ A.X.hom)
  let _ := a.toAlgebra
  have := mvPolynomialEqAdjoin A θ y
  have h1 : LocallyOfFiniteType (aevalIdentity_2 a) := ha ▸ inferInstance
  have : Algebra.FiniteType F R := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  obtain ⟨_, ⟨q, rfl⟩, h3⟩ := nonempty_preirreducible_inter
    (natDegreeEqQ C.θ).isOpenEmbedding.isOpen_range θ.isOpenEmbedding.isOpen_range ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  obtain ⟨f, h4, h5⟩ := qMemV_3 (S := C.S)
    (θ.isOpenEmbedding.isOpen_range.preimage (natDegreeEqQ C.θ).continuous) h3
  have pairIdentity : f ≠ 0 := fun e => h4 (e ▸ zero_mem _)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors pairIdentity)
  obtain ⟨w, hw⟩ := idealBound_2 θ (aevalIdentity_2 (algebraMap C.S (Localization.Away f)) ≫ natDegreeEqQ C.θ) (by
    rintro _ ⟨x, rfl⟩
    exact h5 _ fun e => x.2.ne_top
      (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f)))
  obtain ⟨u, -, hu⟩ := algebraMapIdentity_62 (X := A.X) (Over.homMk θ ha : overSpec_2 F R ⟶ A.X)
    (P := algebraicIndependentEqZero (IsScalarTower.toAlgHom F C.S (Localization.Away f)) ≫ C.θ) hw
  have im : IsOpenImmersion (aevalIdentity_2 w ≫ θ) := hw ▸ inferInstance
  have : IsOpenImmersion (aevalIdentity_2 w) := IsOpenImmersion.of_comp _ θ
  have inj : Function.Injective w := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff, ← Ideal.zero_eq_bot, ← nilradical_eq_zero R,
      ← PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    exact (aevalIdentity_2 w).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  exact dimBound (K := F) ((trdeg_le_of_injective u (funext hu ▸ inj)).trans_eq (trdegEqN_3 pairIdentity))

theorem Et.trdegEqAlgebraicIndependent {A : OverSpecGrpGaloisData F} (C : Et A n) : dim A = n := by
  have e : topologicalKrullDim A.X.left = n := by
    refine le_antisymm ?_ ((withBotLeRingKrullDim_2 C.o).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
        (natDegreeEqQ C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))
    rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun Z => ?_
    obtain ⟨x, hx⟩ := Z.2.nonempty
    obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := x) trivial
    obtain ⟨Z', hZImpl⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
      θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
    rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
      congrArg Subtype.val hZImpl, θ.isOpenEmbedding.coheight_map]
    exact (Order.coheight_le_krullDim Z').trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.boxIdentity_2 θ y))
  rw [dim, e]
  rfl

theorem dimInProof_13 (A : OverSpecGrpGaloisData F) : Nonempty (Et A (dim A)) := by
  obtain ⟨n, ⟨C⟩⟩ := existsGrpObjOver A
  exact C.trdegEqAlgebraicIndependent ▸ ⟨C⟩

end AllData.hSubmoduleZModEqLeAddLeft
