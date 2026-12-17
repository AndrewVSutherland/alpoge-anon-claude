import P.EffectiveAbelianVarieties.EtaleCoordinates.OverSpecCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.NonemptyOfIsPushforward
import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem existsOpenCoverScheme {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem isPullbackInProof {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

section MatrixLinearIndependentCondition
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : MatrixLinearIndependentCondition Y ι)
  (O : ValuationSubring K)

private noncomputable def MatrixLinearIndependentCondition.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem MatrixLinearIndependentCondition.specMapEqAffine (k : ι) : specMapImpl (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private noncomputable def MatrixLinearIndependentCondition.valueImpl (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem specMapIdentity_2 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    specMapImpl (a.comp b) = specMapImpl a ≫ specMapImpl b := by
  rw [specMapImpl, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem aEqB_21 {S : Type} [CommRing S] {a b : R →+* S} (h : specMapImpl a = specMapImpl b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem MatrixLinearIndependentCondition.mvPolynomialEqAlgebraMap_3 {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (specMapImpl a ≫ (c.affine k).fromSpec) ≫ Y.hom = specMapImpl e) : a.comp (c.const k) = e :=
  aEqB_21 (by rw [specMapIdentity_2, c.specMapEqAffine, ← h, Category.assoc])

private theorem MatrixLinearIndependentCondition.starIdentity {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : specMapImpl a ≫ (c.affine k).fromSpec = specMapImpl b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, singleIdentity⟩ := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.specMapIdentity (c.affine k) a
  obtain ⟨hl, evalIdentity⟩ := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.specMapIdentity (c.affine l) b
  refine ⟨?_, c.mvPolynomialEqAlgebraMap_3 ?_, fun i => ?_⟩
  · rw [← singleIdentity, ← ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.valuationIffCoeff hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, specMapIdentity_2, c.specMapEqAffine, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← singleIdentity, ← singleIdentity, ← evalIdentity]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem MatrixLinearIndependentCondition.valueEqEval_2 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.valueImpl O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem MatrixLinearIndependentCondition.ratioEqZero {k : ι} {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : c.valueImpl O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.valueImpl O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, evalIdentity⟩ := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.specMapIdentity (c.affine l) b
  have hk : ⊤ ≤ (specMapImpl b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.valuationIffCoeff hl (c.ratio l k)).2 ((evalIdentity _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.starIdentity (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.rep (c.affine k) hk).symm
  have : b (c.valueImpl O l p) = 0 := by
    rw [c.valueEqEval_2, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i => _ from funext h2,
      ChartsAndUniformization.evalIdentity_49 hp, ← c.valueEqEval_2, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

private noncomputable def MatrixLinearIndependentCondition.idealIdentity_3 : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.valueImpl O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem MatrixLinearIndependentCondition.homogeneousComponentMemIdeal : ∀ p ∈ c.idealIdentity_3 O, ∀ n, homogeneousComponent n p ∈ c.idealIdentity_3 O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem MatrixLinearIndependentCondition.valueEqZero_378 (k : ι) : ∀ p ∈ c.idealIdentity_3 O, c.valueImpl O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.valueImpl O k))).2 (fun _ hx => hx.2 k) hp

private theorem MatrixLinearIndependentCondition.oNeConst (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.valueImpl O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.specMapIdentity (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (specMapImpl (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [specMapImpl, ← c.specMapEqAffine])) hk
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
  have := M.evalEqZero_6 k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_, ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ => Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.valueImpl O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _, mul_assoc, hN,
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

private theorem isPullbackSpecMap [Fintype ι] (k : ι) : IsPullback (specMapImpl (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.chartImpl k ≫ M.space.hom) (specMapImpl O.subtype) := by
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
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.pNeTotalDegree k).comp C)
    (c.const k) (RingHom.ext fun o => (domainIdentity M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem MatrixLinearIndependentCondition.affineEqX (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem affineEqSpecMap : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = specMapImpl (α k) ≫ M.chartImpl k := by
  refine existsOpenCoverScheme _ c.affineEqX _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.starIdentity (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [domainIdentity M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [ratioIdentity M hα] using h2 i
  rwa [specMapIdentity_2, specMapIdentity_2, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = specMapImpl (α k) ≫ M.chartImpl k)
include hj

private theorem chartEqDomain (k : ι) : j ⁻¹ᵁ (M.chartImpl k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.affineEqX x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.chartImpl k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← ratioIdentity M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem isPullbackSpace [Fintype ι] : IsPullback j Y.hom M.space.hom (specMapImpl O.subtype) :=
  isPullbackInProof M.chartImpl M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((chartEqDomain M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (isPullbackSpecMap M hα)

end MatrixLinearIndependentCondition

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {ι : Type} {c : MatrixLinearIndependentCondition A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem existsOverSpec [Fintype ι] (c : MatrixLinearIndependentCondition A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), IsCompositumAlgebraMapCondition c G j := by
  obtain ⟨M⟩ := IdealMvPolynomialSpaceProjData.nonempty_of_isPushforward _ (c.homogeneousComponentMemIdeal O)
  choose α hα using fun k => M.lift k _ (c.valueImpl O k) ((eval₂Hom_X' _ _ _).trans (c.matrixIdentityEqOne k)) (c.valueEqZero_378 O k)
  obtain ⟨j, hj⟩ := affineEqSpecMap M hα
  have hTopLeXIdentity : ∀ {F : Type} [Field F] {i : K →+* F} (P : Pt A i) {k}, ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, ev P.xIdentity_2 _ s = a s) ∧ specMapImpl (a.comp (α k)) ≫ M.chartImpl k = P.xIdentity_2 ≫ j ∧
        ∀ p, a (α k (M.pNeTotalDegree k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.rep (c.affine k) hk
    refine ⟨ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk, ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.optionEquivLeftEqAeval hk, ?_, fun p => ?_⟩
    · rw [specMapIdentity_2, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [evalIdentity_97 M hα, c.valueEqEval_2, c.mvPolynomialEqAlgebraMap_3 ((congrArg (· ≫ _) r).trans (Over.w P.hom))]
  have chartImpl : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.AevalIdentityCondition P x → ∀ k, x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * ev P _ (c.ratio k l) := fun h k hk =>
    have := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl ⟨c.domain, c.ratio, c.affine, c.cover, c.matrixIdentityEqOne, c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, isPullbackSpace M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩, fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.chartImpl M.cover) (flatChart M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.chartImpl k ''ᵁ ⊤) := (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.chartImpl k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := ChartsAndUniformization.pEqSpecMap _ hU
    have hk : ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ c.domain k := by
      rw [← chartEqDomain M hα hj, ← Scheme.Hom.comp_preimage, ← hQ, ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (specMapImpl R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := hTopLeXIdentity P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← specMapIdentity_2] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.matrixIdentityEqOne, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩, one_ne_zero,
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
      rw [← ha, show ev P.xIdentity_2 _ (c.ratio k l) = x l / 1 * (1 / x k) by rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨specMapImpl ((a.comp (α k)).codRestrict R mem) ≫ M.chartImpl k, by
      rw [← Category.assoc, ← specMapIdentity_2]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.chartImpl k ''ᵁ ⊤, k, (ChartsAndUniformization.schemeSpecIso_2 _).comp (M.pNeTotalDegree k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (ChartsAndUniformization.surjectiveInProof_21 _).comp fun s => ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.gEqInl k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, chartEqDomain M hα hj]
    · obtain ⟨hk', hx'⟩ := chartImpl hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := hTopLeXIdentity P hk'
      rw [← h3]
      refine ((ChartsAndUniformization.specMapIdentity_8 _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end ExplicitAbelianVarieties
