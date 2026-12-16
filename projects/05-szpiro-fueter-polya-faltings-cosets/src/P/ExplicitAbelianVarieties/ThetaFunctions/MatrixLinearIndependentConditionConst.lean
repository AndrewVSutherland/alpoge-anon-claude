import P.ExplicitAbelianVarieties.ThetaFunctions.AppLEScheme2
import P.ExplicitAbelianVarieties.ThetaFunctions.OverSpecCondition
import P.ExplicitAbelianVarieties.ThetaFunctions.NonemptyOfIsPushforward

section

open ExplicitBounds.DimCondition ExplicitBounds.TorusAlgebraization
namespace ExplicitAbelianVarieties

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {ι : Type} {c : MatrixLinearIndependentCondition A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def mvPolynomialInProof_49 (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

private theorem mvPolynomialTotalDegree (k : ι) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) :
    (mvPolynomialInProof_49 k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

private theorem evalIdentity_190 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ)
    (p : MvPolynomial ι S) :
    eval₂ e x (mvPolynomialInProof_49 k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [mvPolynomialInProof_49, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

private theorem evalEqZero_84 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ}
    {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (mvPolynomialInProof_49 k n p) = 0 := by
  rw [mvPolynomialInProof_49, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

private theorem mvPolynomialIdentity_27 (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

private theorem subalgebraMetricIdentity_11 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    subalgebraMetric P U s = appLEScheme_3 h s :=
  sectionValueEqAppLEScheme_2 h s

noncomputable def constantsImpl (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

private theorem fromSpecEqSpecMap (hU : IsAffineOpen U) :
    hU.fromSpec ≫ g = specInProof_5 (constantsImpl g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

private theorem subalgebraMetricIdentity_10 {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R}
    (he : P ≫ g = specInProof_5 e) (a : S) :
    subalgebraMetric P U (constantsImpl g U a) = e a :=
  (sectionValueIdentity_4 hP g (U := ⊤) le_top _).trans (he ▸ sectionValueIdentity_3 e a)

private theorem isUnitPresheaf {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (constantsImpl g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

private theorem isReducedPullback_2 (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (specInProof_5 σ) (specInProof_5 (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

private theorem isReducedPullback_3 (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (constantsImpl g U)).IsRadical) :
    IsReduced (pullback g (specInProof_5 (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover :=
    Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [fromSpecEqSpecMap]
  exact isReducedPullback_2 _ I (h y)

end

theorem IsCompositumAlgebraMapCondition.isWeightedHomogeneousAeval (h : IsCompositumAlgebraMapCondition c G j) {F : Type} [Field F] {i : K →+* F}
    (P : AdditiveOverSpecCarrier A i) :
    (P.specInProof_2 ≫ j) ≫ G.hom = specInProof_5 (i.comp O.subtype) := by
  rw [Category.assoc, h.specIdentity.w, ← Category.assoc,
    show P.specInProof_2 ≫ A.X.hom = specInProof_5 i from Over.w P.overSpec_3,
    ← Spec.map_comp]
  rfl

theorem IsCompositumAlgebraMapCondition.aevalIdentity_78 (h : IsCompositumAlgebraMapCondition c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F)
      (P : AdditiveOverSpecCarrier A i) x,
      c.AevalIdentityCondition P.specInProof_2 x → x k = 1 → ∀ p,
        subalgebraMetric (P.specInProof_2 ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n)
      (hq : q.totalDegree < n * m)
    (e : φ p ^ m = constantsImpl G.hom U π * φ q) (P : AlgebraMapCarrier_2 A) (y : ι →
      AlgebraicClosureCarrier) (hy : c.AevalIdentityCondition P.specInProof_2 y) :
    aeval y (map O.subtype (mvPolynomialInProof_49 k n p ^ m - C π * mvPolynomialInProof_49 k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, evalEqZero_84 _ hk hp,
      evalEqZero_84 _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.AevalIdentityCondition P.specInProof_2 fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.specInProof_2 ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [subalgebraMetric, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (appLEScheme_3 hP) e
  rw [map_pow, map_mul, ← subalgebraMetricIdentity_11, ← subalgebraMetricIdentity_11, ← subalgebraMetricIdentity_11, h₁, h₁,
    subalgebraMetricIdentity_10 _ hP (h.isWeightedHomogeneousAeval P)] at h₂
  have h₃ := mvPolynomialIdentity_27 ((algebraMap K AlgebraicClosureCarrier).comp O.subtype)
    (((mvPolynomialTotalDegree k hp).pow m).sub ((mvPolynomialTotalDegree k hq).C_mul π))
      (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, evalIdentity_190 _ (by
    exact inv_mul_cancel₀ hk),
    evalIdentity_190 _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem IsCompositumAlgebraMapCondition.isReducedPullback [IsDiscreteValuationRing O] (h : IsCompositumAlgebraMapCondition c G j)
    {π : O.toSubring}
    (hπ : Irreducible π) (law : CountableIsDomainCondition c O.toSubring π) :
    IsReduced (pullback G.hom (specInProof_5 (IsLocalRing.residue O))) := by
  refine isReducedPullback_3 G.hom (IsLocalRing.maximalIdeal O) fun y₀ => ?_
  obtain ⟨U, k, φ, hy₀, hU, hφ, hk, logHeightLeFinrank⟩ := h.valuationConditionIff y₀
  refine ⟨U, hy₀, hU, ?_⟩
  have hπ' : Irreducible (M := O) π := hπ
  rw [hπ'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rintro s ⟨m, hm⟩
  obtain rfl | hm₀ := eq_or_ne m 0
  · rw [pow_zero, ← Ideal.eq_top_iff_one] at hm
    exact hm ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hm
  obtain ⟨p, rfl⟩ := hφ s
  obtain ⟨q, rfl⟩ := hφ t
  refine hU.mem_ideal_iff.2 fun y hy => ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  by_cases hj : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hj
    refine (isUnitPresheaf G.hom hy ?_).dvd
    rw [← Scheme.Hom.comp_apply, h.specIdentity.w, Scheme.Hom.comp_apply]
    exact fun hx => (A.X.hom x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsUnit.mk0 (π : K) fun h₀ => hπ.ne_zero (Subtype.ext h₀)))
  have := h.flat
  have := h.proper
  obtain ⟨F, _, _, _, _, R, _, e, η, hR, -, hη⟩ := comapEqToSubring h.specIdentity hj
  let P : AdditiveOverSpecCarrier A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.specInProof_2 ≫ j = specInProof_5 (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ :
    ⊤ ≤ (P.specInProof_2 ≫ j) ⁻¹ᵁ U ∧ ∀ s, subalgebraMetric (P.specInProof_2 ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ specMapIdentity_6 hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.specInProof_2 ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.AevalIdentityCondition P.specInProof_2 x := by
    have h₄ : subalgebraMetric P.specInProof_2 (c.domain k) (c.ratio k k) = 1 := by
      rw [c.matrixIdentityEqOne, subalgebraMetricIdentity_11 h₃, map_one]
    exact ⟨fun i => subalgebraMetric P.specInProof_2 (c.domain k) (c.ratio k i), h₄, k, h₃, by
      simp only [h₄, isUnit_one],
      fun i => by simp only [h₄, one_mul]⟩
  have h₅ := logHeightLeFinrank F _ P _ hx h₄
  have hg : GeneratesInProof R x 1 := by
    refine ⟨one_ne_zero, fun i => ?_, k, h₄ ▸ one_ne_zero, by simp only [h₄, div_one, one_mem]⟩
    have h₆ := h₅ (X i)
    rw [eval₂_X, h₂] at h₆
    rw [div_one, ← h₆]
    exact (ψ _).2
  have hp : p.totalDegree < p.totalDegree + q.totalDegree + 1 := by omega
  have hq : q.totalDegree < (p.totalDegree + q.totalDegree + 1) * m :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm₀))
  have hr := (law F R hR).reduced _ _ _ m (mvPolynomialTotalDegree k hp)
    (mvPolynomialTotalDegree k hq)
    (h.aevalIdentity_78 logHeightLeFinrank hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (subalgebraMetricIdentity_10 G.hom h₁ (h.isWeightedHomogeneousAeval P) π)
  have h₈ := (evalIdentity_190 _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (constantsImpl G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans
      (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.TorusAlgebraization
namespace ExplicitAbelianVarieties

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem existsOpenCoverScheme {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k,
    U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l →
      a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans
      (Category.assoc _ _ _))

private theorem isPullbackInProof {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι →
    Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y,
      f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans
      (Category.id_comp _).symm)

section MatrixLinearIndependentCondition
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : MatrixLinearIndependentCondition Y ι)
  (O : ValuationSubring K)

noncomputable def MatrixLinearIndependentCondition.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem MatrixLinearIndependentCondition.specMapEqAffine (k : ι) :
    specInProof_5 (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

noncomputable def MatrixLinearIndependentCondition.valueImpl (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem specMapIdentity_2 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    specInProof_5 (a.comp b) = specInProof_5 a ≫ specInProof_5 b := by
  rw [specInProof_5, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem aEqB_21 {S : Type} [CommRing S] {a b : R →+* S}
    (h : specInProof_5 a = specInProof_5 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem MatrixLinearIndependentCondition.mvPolynomialEqAlgebraMap_3 {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (specInProof_5 a ≫ (c.affine k).fromSpec) ≫ Y.hom = specInProof_5 e) :
      a.comp (c.const k) = e :=
  aEqB_21 (by rw [specMapIdentity_2, c.specMapEqAffine, ← h, Category.assoc])

private theorem MatrixLinearIndependentCondition.starIdentity {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left,
    c.domain l) →+* R}
    (H : specInProof_5 a ≫ (c.affine k).fromSpec = specInProof_5 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, singleIdentity⟩ := specMapIdentity_6 (c.affine k) a
  obtain ⟨hl, evalIdentity⟩ := specMapIdentity_6 (c.affine l) b
  refine ⟨?_, c.mvPolynomialEqAlgebraMap_3 ?_, fun i => ?_⟩
  · rw [← singleIdentity, ← basicOpenIffIsUnit_3 hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, specMapIdentity_2, c.specMapEqAffine, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← singleIdentity, ← singleIdentity, ← evalIdentity]
    exact this.trans (congrArg (fun P => _ * subalgebraMetric P _ _) H)

private theorem MatrixLinearIndependentCondition.valueEqEval_2 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.valueImpl O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem MatrixLinearIndependentCondition.ratioEqZero {k : ι} {p : MvPolynomial ι O} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (h : c.valueImpl O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.valueImpl O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, evalIdentity⟩ := specMapIdentity_6 (c.affine l) b
  have hk : ⊤ ≤ (specInProof_5 b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (basicOpenIffIsUnit_3 hl (c.ratio l k)).2
      ((evalIdentity _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.starIdentity (specEqP (c.affine k) hk).symm
  have : b (c.valueImpl O l p) = 0 := by
    rw [c.valueEqEval_2, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i =>
      _ from funext h2,
      evalIdentity_60 hp, ← c.valueEqEval_2, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

noncomputable def MatrixLinearIndependentCondition.idealIdentity_3 : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.valueImpl O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem MatrixLinearIndependentCondition.homogeneousComponentMemIdeal :
    ∀ p ∈ c.idealIdentity_3 O, ∀ n, homogeneousComponent n p ∈ c.idealIdentity_3 O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem MatrixLinearIndependentCondition.valueEqZero_378 (k : ι) : ∀ p ∈ c.idealIdentity_3 O, c.valueImpl O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.valueImpl O k))).2 (fun _ hx => hx.2 k) hp

private theorem MatrixLinearIndependentCondition.oNeConst (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.valueImpl O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := specMapIdentity_6 (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (specInProof_5 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [specInProof_5, ← c.specMapEqAffine])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, nonZeroDivisors.coe_ne_zero o, ?_⟩
    rw [eval₂_C, ← map_mul, MatrixLinearIndependentCondition.valueImpl, eval₂Hom_C]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_ne_zero ho ho', ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, eval₂_add]
    simp only [MatrixLinearIndependentCondition.valueImpl, eval₂Hom_C, RingHom.comp_apply, MulMemClass.coe_mul, map_mul,
      ValuationSubring.coe_subtype]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, MatrixLinearIndependentCondition.valueImpl, eval₂Hom_X']
    ring

variable {c O} (M : IdealMvPolynomialSpaceProjData (c.idealIdentity_3 O)) {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)}
  (hα : ∀ k, (α k).comp (M.pNeTotalDegree k) = c.valueImpl O k)
include hα

private theorem evalIdentity_97 (k : ι) (p : MvPolynomial ι O) : α k (M.pNeTotalDegree k p) = c.valueImpl O k p :=
  RingHom.congr_fun (hα k) p

private theorem ratioIdentity (k i : ι) : α k (M.pNeTotalDegree k (X i)) = c.ratio k i :=
  (evalIdentity_97 M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem domainIdentity (k : ι) (o : O) : α k (M.pNeTotalDegree k (C o)) = c.const k o :=
  (evalIdentity_97 M hα k _).trans (eval₂Hom_C _ _ _)

private theorem injectiveInProof_141 [Fintype ι] (k : ι) : Function.Injective (α k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨n, p, hp, rfl⟩ := M.gEqInl k s
  choose N hN using c.ratioEqZero O hp ((evalIdentity_97 M hα k p).symm.trans hs)
  have := M.evalEqZero_6 k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_,
    ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ =>
      Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.valueImpl O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _,
      mul_assoc, hN,
      mul_zero]⟩)
  rwa [map_mul, map_pow, M.hOneIdentity_7, one_pow, one_mul] at this

private theorem flatChart [Fintype ι] (k : ι) : Flat (M.chartImpl k ≫ M.space.hom) := by
  rw [M.hChartEqSpecMap, Flat.SpecMap_iff]
  let := ((M.pNeTotalDegree k).comp C).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun s ⟨o, ho⟩ => ?_)
  have h1 : c.const k (o : O) * α k s = 0 := by
    rw [← domainIdentity M hα, ← map_mul]
    exact (congrArg (α k) ho).trans (map_zero _)
  have u : IsUnit (c.const k (o : O)) :=
    (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.coe_ne_zero o))).map _
  exact injectiveInProof_141 M hα k ((u.mul_right_eq_zero.1 h1).trans (map_zero _).symm)

private theorem isPullbackSpecMap [Fintype ι] (k : ι) :
    IsPullback (specInProof_5 (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.chartImpl k ≫ M.space.hom) (specInProof_5 O.subtype) := by
  rw [M.hChartEqSpecMap, ← c.specMapEqAffine]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.pNeTotalDegree k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (domainIdentity M hα k o).symm ▸
          (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.ne_zero ho))).map (c.const k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := c.oNeConst O k s
        exact ⟨(M.pNeTotalDegree k q, ⟨_, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩),
          (congrArg _ (domainIdentity M hα k o)).trans (h.trans (evalIdentity_97 M hα k q).symm)⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (injectiveInProof_141 M hα k h)⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization
    ((M.pNeTotalDegree k).comp C)
    (c.const k) (RingHom.ext fun o => (domainIdentity M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem MatrixLinearIndependentCondition.affineEqX (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem affineEqSpecMap : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = specInProof_5 (α k) ≫ M.chartImpl k := by
  refine existsOpenCoverScheme _ c.affineEqX _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.starIdentity (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [domainIdentity M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [ratioIdentity M hα] using h2 i
  rwa [specMapIdentity_2, specMapIdentity_2, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k,
    (c.affine k).fromSpec ≫ j = specInProof_5 (α k) ≫ M.chartImpl k)
include hj

private theorem chartEqDomain (k : ι) : j ⁻¹ᵁ (M.chartImpl k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.affineEqX x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.chartImpl k).opensRange) = PrimeSpectrum.basicOpen
    (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← ratioIdentity M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem isPullbackSpace [Fintype ι] :
    IsPullback j Y.hom M.space.hom (specInProof_5 O.subtype) :=
  isPullbackInProof M.chartImpl M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((chartEqDomain M hα hj k).trans (c.affine k).opensRange_fromSpec.symm))
      (isPullbackSpecMap M hα)

end MatrixLinearIndependentCondition

variable {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {ι : Type} {c : MatrixLinearIndependentCondition A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem existsOverSpec [Fintype ι] (c : MatrixLinearIndependentCondition A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), IsCompositumAlgebraMapCondition c G j := by
  obtain ⟨M⟩ := IdealMvPolynomialSpaceProjData.nonempty_of_isPushforward _ (c.homogeneousComponentMemIdeal O)
  choose α hα using fun k => M.lift k _ (c.valueImpl O k) ((eval₂Hom_X' _ _ _).trans (c.matrixIdentityEqOne k))
    (c.valueEqZero_378 O k)
  obtain ⟨j, hj⟩ := affineEqSpecMap M hα
  have hTopLeXIdentity : ∀ {F : Type} [Field F] {i : K →+* F} (P : AdditiveOverSpecCarrier A i) {k},
    ⊤ ≤ P.specInProof_2 ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, subalgebraMetric P.specInProof_2 _ s = a s) ∧
        specInProof_5 (a.comp (α k)) ≫ M.chartImpl k = P.specInProof_2 ≫ j ∧
        ∀ p, a (α k (M.pNeTotalDegree k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := specEqP (c.affine k) hk
    refine ⟨appLEScheme_3 hk, sectionValueEqAppLEScheme_2 hk, ?_, fun p => ?_⟩
    · rw [specMapIdentity_2, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [evalIdentity_97 M hα, c.valueEqEval_2,
        c.mvPolynomialEqAlgebraMap_3 ((congrArg (· ≫ _) r).trans (Over.w P.overSpec_3))]
  have chartImpl : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.AevalIdentityCondition P x → ∀ k,
    x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * subalgebraMetric P _ (c.ratio k l) := fun h k hk =>
    have := OverSpecOpensFromSpecData.PrimeValCondition.chartImpl ⟨c.domain, c.ratio, c.affine, c.cover, c.matrixIdentityEqOne,
      c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, isPullbackSpace M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩,
    fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.chartImpl M.cover)
      (flatChart M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.chartImpl k ''ᵁ ⊤) :=
      (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.chartImpl k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := pEqSpec_2 _ hU
    have hk : ⊤ ≤ P.specInProof_2 ⁻¹ᵁ c.domain k := by
      rw [← chartEqDomain M hα hj, ← Scheme.Hom.comp_preimage, ← hQ,
        ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (specInProof_5 R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := hTopLeXIdentity P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← specMapIdentity_2] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.matrixIdentityEqOne, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩,
      one_ne_zero,
      fun l => ?_, k, by simp [one], by simp [one]⟩
    simp only [div_one, ← ratioIdentity M hα]
    exact (RingHom.congr_fun (aEqB_21 h1) _).symm ▸ (φ (M.pNeTotalDegree k (X l))).2
  · rintro ⟨x, hx, -, h1, k, hk, h2⟩
    obtain ⟨hk', hx'⟩ := chartImpl hx k hk
    obtain ⟨a, ha, h3, h4⟩ := hTopLeXIdentity P hk'
    have mem : ∀ s, a.comp (α k) s ∈ R := fun s => by
      obtain ⟨n, p, -, rfl⟩ := M.gEqInl k s
      rw [RingHom.comp_apply, h4]
      refine eval₂_mem (p := p) (f := i.comp O.subtype) (fun m _ => hR _ (p.coeff m).2) fun l => ?_
      rw [← ha, show subalgebraMetric P.specInProof_2 _ (c.ratio k l) = x l / 1 * (1 / x k) by
        rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨specInProof_5 ((a.comp (α k)).codRestrict R mem) ≫ M.chartImpl k, by
      rw [← Category.assoc, ← specMapIdentity_2]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.chartImpl k ''ᵁ ⊤, k, (schemeSpecIso _).comp (M.pNeTotalDegree k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (surjectiveInProof_27 _).comp fun s =>
        ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.gEqInl k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, chartEqDomain M hα hj]
    · obtain ⟨hk', hx'⟩ := chartImpl hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := hTopLeXIdentity P hk'
      rw [← h3]
      refine ((specIdentity_20 _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

open NumberField CategoryTheory

theorem lawIsLocalRing : NumberFieldIrreducibleCondition := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (localRingImpl w)) := by
    rw [localRingImpl, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal
      (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := existsOverSpec c (localRingImpl w)
  obtain ⟨d, hd⟩ := h.existsSpecIdentityProper law
  obtain ⟨_, k⟩ := h.existsGrpObjGrp hd
  exact ⟨Grp.mk G, h.proper, h.algebraMapLocalization (h.isReducedPullback hπ law), k⟩

end ExplicitAbelianVarieties
