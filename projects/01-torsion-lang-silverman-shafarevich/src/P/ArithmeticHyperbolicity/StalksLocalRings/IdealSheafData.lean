import P.ArithmeticHyperbolicity.StalksLocalRings.StalkIdealBot
import P.ArithmeticHyperbolicity.StalksLocalRings.ChartEqPresheafStalk

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting MvPolynomial

namespace Arithmetic.Hyperbolic.Log.StalkMapStalkTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem baseConditionSpec_2 (A : Subalgebra k K) :
    BaseCondition_2 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) := by
  intro q
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ _).mp ?_
  intro a ha
  have h0 : (A.val a : K) = 0 := by
    by_contra h
    exact ha (isUnit_iff_ne_zero.mpr h)
  have : a = 0 := Subtype.ext h0
  rw [this]
  exact q.asIdeal.zero_mem

theorem presheafStalkIdentity_4 (A : Subalgebra k K) (q : Spec (CommRingCat.of A)) (a : A) :
    presheafStalk_2 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (baseConditionSpec_2 A) q
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = (a : K) := by
  have h1 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (baseConditionSpec_2 A q)).hom
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      (Spec (CommRingCat.of A)).presheaf.germ ⊤
        ((Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (specCommRingCat K)) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes
      (Spec (CommRingCat.of A)).presheaf (U := ⊤) trivial (baseConditionSpec_2 A q)) _
  have h2 := Scheme.Hom.germ_stalkMap_apply (Spec.map (CommRingCat.ofHom A.val.toRingHom)) ⊤
    (specCommRingCat K) trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  have h3 : (Spec.map (CommRingCat.ofHom A.val.toRingHom)).app ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (A.val a) :=
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom A.val.toRingHom)) a).symm
  have h4 := ConcreteCategory.congr_hom
    (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of K) (x := specCommRingCat K)) (A.val a)
  simp only [presheafStalk_2, RingHom.comp_apply, CommRingCat.hom_comp]
  rw [h1, h2, h3]
  erw [← h4, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  exact IsLocalization.lift_eq _ _

theorem presheafStalkIdentity_2 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : BaseCondition_2 η)
    (U : X.Opens) (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    presheafStalk_2 η hη x (X.presheaf.germ U x hx s) = presheafStalk_2 η hη y (X.presheaf.germ U y hy s) := by
  have key : ∀ z (hz : z ∈ U), (X.presheaf.stalkSpecializes (hη z)).hom (X.presheaf.germ U z hz s)
      = X.presheaf.germ U (η.base (specCommRingCat K)) ((hη z).mem_open U.isOpen hz) s := fun z hz =>
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hz (hη z)) s
  simp only [presheafStalk_2, RingHom.comp_apply, CommRingCat.hom_comp, key]

theorem presheafStalkIdentity_3 {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : BaseCondition_2 η) (existsCongr : BaseCondition_2 η') (h : η' ≫ π = η)
    (V : X.Opens) (s : Γ(X, V)) (x' : X') (hx : π.base x' ∈ V) :
    presheafStalk_2 η' existsCongr x' (X'.presheaf.germ (π ⁻¹ᵁ V) x' hx (π.app V s)) =
      presheafStalk_2 η hη (π.base x') (X.presheaf.germ V (π.base x') hx s) := by
  rw [← Scheme.Hom.germ_stalkMap_apply, presheafStalkIdentity π hη existsCongr h]

theorem aevalIdentity_372 {σ : Type} (x : σ → K) (c : σ) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) : aeval (fun i => x i / x c) p = aeval x p / x c ^ d := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_div, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl : (m.sum fun _ e => e) = d := by
    have := hp (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdegImpl]
  rfl

theorem aevalMemChart_6 (Y : Model k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k}
    {d : ℕ} (hp : p.IsHomogeneous d) : aeval Y.x p / Y.x c ^ d ∈ Y.chartImpl c := by
  rw [← aevalIdentity_372 _ _ hp, Model.chartImpl, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem quasiCompactInProof_9 {Y : Model k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X} (hι : IsOpenImmersionSpecCondition Y f η ι)
    (b : Fin (Y.M + 1)) : QuasiCompact (ι b) := by
  have hO : ∀ c, IsOpenImmersion (ι c) := fun c => (hι.1 c).1
  refine @HasAffineProperty.of_iSup_eq_top _ _
    AlgebraicGeometry.instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat _ _
    (ι b) _ (fun c => (⟨(ι c).opensRange, isAffineOpen_opensRange _⟩ : X.affineOpens)) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨c, q, hq⟩ := hι.2.1 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, q, hq⟩
  · intro c
    refine isCompact_iff_compactSpace.mp ?_
    have hs : ((ι b ⁻¹ᵁ (ι c).opensRange : (Spec (CommRingCat.of (Y.chartImpl b))).Opens) :
        Set (Spec (CommRingCat.of (Y.chartImpl b)))) =
        (PrimeSpectrum.basicOpen (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) :
          Set (PrimeSpectrum (Y.chartImpl b))) :=
      Set.ext fun q => hι.2.2 b c q
    have hc := PrimeSpectrum.isCompact_basicOpen
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b)
    rw [← hs] at hc
    exact hc

def awayMvPolynomial_2 (Y : Model k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) : Y.chartImpl c :=
  ⟨aeval Y.x p / Y.x c ^ d, aevalMemChart_6 Y c hp⟩

def specCommRingCat_8 (Y : Model k K) (c : Fin (Y.M + 1)) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d) :
    (Spec (CommRingCat.of (Y.chartImpl c))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span (Set.range fun l => awayMvPolynomial_2 Y c (hg l))).map
    (Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl c))).inv.hom)

section MatrixLinearIndependentCondition

variable {Y : Model k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
  {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X}
  [∀ b, IsOpenImmersion (ι b)]

theorem baseMemTop (hι : IsOpenImmersionSpecCondition Y f η ι) (c : Fin (Y.M + 1)) :
    η.base (specCommRingCat K) ∈ (ι c) ''ᵁ ⊤ := by
  rw [← (hι.1 c).2.2]
  exact ⟨_, trivial, rfl⟩

theorem appMemIdeal (hι : IsOpenImmersionSpecCondition Y f η ι) (hη : BaseCondition_2 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (b c : Fin (Y.M + 1)) (l : Fin s) (H : IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤))) :
    (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl c))).inv (awayMvPolynomial_2 Y c (hg l)))) ∈
      (specCommRingCat_8 Y b hg).ideal ⟨_, H⟩ := by
  set t : Y.chartImpl b := ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ with ht
  have hWleImpl : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ (Spec (CommRingCat.of (Y.chartImpl b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl b))).inv t) := by
    intro q hq
    rw [basicOpen_eq_of_affine]
    obtain ⟨q', -, hq'⟩ := hq
    exact (hι.2.2 b c q).mp ⟨q', hq'⟩
  have hu : IsUnit ((Spec (CommRingCat.of (Y.chartImpl b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl b))).inv t)) := by
    have h0 := RingedSpace.isUnit_res_basicOpen (Spec (CommRingCat.of (Y.chartImpl b))).toRingedSpace
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl b))).inv t)
    have h1 := h0.map ((Spec (CommRingCat.of (Y.chartImpl b))).presheaf.map (homOfLE hWleImpl).op).hom
    convert h1 using 1
    exact (ConcreteCategory.congr_hom ((Spec (CommRingCat.of (Y.chartImpl b))).presheaf.map_comp _ _)
      _)
  obtain ⟨u, hu⟩ := hu
  have hq0Impl : (Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom)).base (specCommRingCat K) ∈
      (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) := by
    have e : (ι b).base ((Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom)).base (specCommRingCat K)) =
        η.base (specCommRingCat K) := by
      rw [← (hι.1 b).2.2]
      rfl
    change (ι b).base _ ∈ (ι c) ''ᵁ ⊤
    rw [e]
    exact baseMemTop hι c
  have hq1Impl : (ι c).base ((Spec.map (CommRingCat.ofHom (Y.chartImpl c).val.toRingHom)).base (specCommRingCat K)) ∈
      (ι c) ''ᵁ ⊤ := ⟨_, trivial, rfl⟩
  have hChartPresheafStalk : ∀ a : Y.chartImpl b, presheafStalk_2 _ (baseConditionSpec_2 (Y.chartImpl b)) _
      ((Spec (CommRingCat.of (Y.chartImpl b))).presheaf.germ _ _ hq0Impl
        ((Spec (CommRingCat.of (Y.chartImpl b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl b))).inv a))) = (a : K) := fun a => by
    rw [TopCat.Presheaf.germ_res_apply]
    exact presheafStalkIdentity_4 _ _ a
  have valuationIff_5 : presheafStalk_2 _ (baseConditionSpec_2 (Y.chartImpl b)) _
      ((Spec (CommRingCat.of (Y.chartImpl b))).presheaf.germ _ _ hq0Impl u.inv) =
      (Y.x c / Y.x b)⁻¹ := by
    have h1 := congrArg (fun z => presheafStalk_2 _ (baseConditionSpec_2 (Y.chartImpl b)) _
      ((Spec (CommRingCat.of (Y.chartImpl b))).presheaf.germ _ _ hq0Impl z)) u.val_inv
    simp only [map_mul, map_one, hu, hChartPresheafStalk t] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have sumLeIsNonarchimedean : presheafStalk_2 _ (baseConditionSpec_2 (Y.chartImpl b)) _
      ((Spec (CommRingCat.of (Y.chartImpl b))).presheaf.germ _ _ hq0Impl
        ((ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl c))).inv (awayMvPolynomial_2 Y c (hg l)))))) =
      aeval Y.x (g l) / Y.x c ^ d := by
    refine (presheafStalkIdentity_3 (ι b) hη (baseConditionSpec_2 (Y.chartImpl b)) (hι.1 b).2.2 _ _ _ hq0Impl).trans ?_
    refine (presheafStalkIdentity_2 η hη _ _ hq0Impl hq1Impl).trans ?_
    refine (presheafStalkIdentity_3 (ι c) hη (baseConditionSpec_2 (Y.chartImpl c)) (hι.1 c).2.2 _ _ _
      hq1Impl).symm.trans ?_
    rw [Scheme.Hom.appIso_inv_app_apply]
    erw [TopCat.Presheaf.germ_res_apply]
    exact presheafStalkIdentity_4 _ _ _
  have key : (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl c))).inv (awayMvPolynomial_2 Y c (hg l)))) =
      (Spec (CommRingCat.of (Y.chartImpl b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl b))).inv (awayMvPolynomial_2 Y b (hg l))) *
        u.inv ^ d := by
    apply (injectivePresheafStalk _ (baseConditionSpec_2 (Y.chartImpl b)) _).comp
      (germ_injective_of_isIntegral _ _ hq0Impl)
    simp only [Function.comp_apply, map_mul, map_pow]
    rw [sumLeIsNonarchimedean, hChartPresheafStalk, valuationIff_5]
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    simp only [awayMvPolynomial_2, inv_div, div_pow]
    field_simp
  rw [key, specCommRingCat_8, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)))

theorem isAffineOpen_2 (hι : IsOpenImmersionSpecCondition Y f η ι) (b c : Fin (Y.M + 1)) :
    IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤)) := by
  have e : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) = (Spec (CommRingCat.of (Y.chartImpl b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl b))).inv
        ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩) := by
    rw [basicOpen_eq_of_affine]
    ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q', -, hq'⟩ := h
      exact (hι.2.2 b c q).mp ⟨q', hq'⟩
    · obtain ⟨q', hq'⟩ := (hι.2.2 b c q).mpr h
      exact ⟨q', trivial, hq'⟩
  rw [e]
  exact (isAffineOpen_top _).basicOpen _

variable (ι) in
def idealSheafData_9 {s d : ℕ} {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) : X.IdealSheafData :=
  ⨅ b, (specCommRingCat_8 Y b hg).map (ι b)

theorem comapIdentity_34 (hι : IsOpenImmersionSpecCondition Y f η ι) (hη : BaseCondition_2 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) : (idealSheafData_9 ι hg).comap (ι c) = specCommRingCat_8 Y c hg := by
  apply le_antisymm
  · exact (Scheme.IdealSheafData.comap_mono (ι c) (iInf_le _ c)).trans
      (Scheme.IdealSheafData.comap_map_le _ _)
  · apply Scheme.IdealSheafData.le_of_isAffine
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, specCommRingCat_8,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [idealSheafData_9, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf]
    intro b
    have := quasiCompactInProof_9 hι b
    rw [Scheme.IdealSheafData.ideal_map _ _ _ (isAffineOpen_2 hι b c), Ideal.mem_comap]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    exact appMemIdeal hι hη hg b c l _

theorem presheafEqIdeal_2 (hι : IsOpenImmersionSpecCondition Y f η ι) (hη : BaseCondition_2 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) (q : Spec (CommRingCat.of (Y.chartImpl c))) :
    ∃ e : Fin s → X.presheaf.stalk ((ι c).base q),
      (∀ l, presheafStalk_2 η hη _ (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
        stalkIdeal (idealSheafData_9 ι hg) ((ι c).base q) = Ideal.span (Set.range e) := by
  have hψ : Function.Bijective ((ι c).stalkMap q).hom :=
    ConcreteCategory.bijective_of_isIso ((ι c).stalkMap q)
  let aevalEqZero_7 : Fin s → (Spec (CommRingCat.of (Y.chartImpl c))).presheaf.stalk q := fun l =>
    (Spec (CommRingCat.of (Y.chartImpl c))).presheaf.germ ⊤ q trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.chartImpl c))).inv (awayMvPolynomial_2 Y c (hg l)))
  have hinv : ∀ l, ((ι c).stalkMap q).hom ((inv ((ι c).stalkMap q)).hom (aevalEqZero_7 l)) = aevalEqZero_7 l :=
    fun l => by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  refine ⟨fun l => (inv ((ι c).stalkMap q)).hom (aevalEqZero_7 l), fun l => ?_, ?_⟩
  · rw [← presheafStalkIdentity (ι c) hη (baseConditionSpec_2 (Y.chartImpl c)) (hι.1 c).2.2 q, hinv]
    exact presheafStalkIdentity_4 _ _ _
  · have h1 := stalkIdeal_comap (ι c) (idealSheafData_9 ι hg) q
    rw [comapIdentity_34 hι hη hg c,
      stalkIdealEqIdeal (specCommRingCat_8 Y c hg) ⟨⊤, isAffineOpen_top _⟩ (x := q) trivial,
      specCommRingCat_8, Scheme.IdealSheafData.ofIdealTop_ideal] at h1
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      Ideal.map_span, ← Set.range_comp] at h1
    rw [← Ideal.comap_map_of_bijective _ hψ (I := Ideal.span (Set.range _)), Ideal.map_span,
      ← Set.range_comp]
    have hcomp : (((ι c).stalkMap q).hom ∘ fun l => (inv ((ι c).stalkMap q)).hom (aevalEqZero_7 l)) =
        aevalEqZero_7 := funext hinv
    rw [hcomp]
    have h2 : Ideal.span (Set.range aevalEqZero_7) = Ideal.map ((ι c).stalkMap q).hom
        (stalkIdeal (idealSheafData_9 ι hg) ((ι c).base q)) := by
      rw [← h1]
      rfl
    rw [h2, Ideal.comap_map_of_bijective _ hψ]

end MatrixLinearIndependentCondition

theorem presheafEqIdeal {Y : Model k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X}
    (hι : IsOpenImmersionSpecCondition Y f η ι) (hη : BaseCondition_2 η) {s d : ℕ} (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) : ∃ J : X.IdealSheafData, ∀ (x : X) (c : Fin (Y.M + 1))
      (q : PrimeSpectrum (Y.chartImpl c)), (ι c).base q = x → ∃ e : Fin s → X.presheaf.stalk x,
        (∀ l, presheafStalk_2 η hη x (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
          stalkIdeal J x = Ideal.span (Set.range e) := by
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι.1 b).1
  refine ⟨idealSheafData_9 ι hg, fun x c q hx => ?_⟩
  subst hx
  exact presheafEqIdeal_2 hι hη hg c q

end Arithmetic.Hyperbolic.Log.StalkMapStalkTheory
