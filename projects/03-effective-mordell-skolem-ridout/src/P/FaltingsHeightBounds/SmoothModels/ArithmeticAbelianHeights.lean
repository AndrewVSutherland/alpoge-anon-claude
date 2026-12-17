import P.FaltingsHeightBounds.SmoothModels.NumberFieldAbelianVarietyCondition
import P.FaltingsHeightBounds.SmoothModels.MvPolynomialToRingHom

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.NumberFieldWeierstrassCurveCondition_94
open Dual AlgebraicGeometry NumberField Neron AlgebraicNumberSetting AllData ChartsAndUniformization MvPolynomial CategoryTheory Limits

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
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : ExplicitAbelianVarieties.MatrixLinearIndependentCondition Y ι)
  (O : Type) [CommRing O] [Algebra O K]

private def domainInProof_2 (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem specMapEqAffine_2 (k : ι) : GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (domainInProof_2 c k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private def mvPolynomialDomain (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((domainInProof_2 c k).comp (algebraMap O K)) (c.ratio k)

omit [CommRing R] in
private theorem specMapIdentity_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (a.comp b) = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl a ≫ GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl b := by
  rw [GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl, CommRingCat.ofHom_comp, Spec.map_comp]

omit [CommRing R] in
private theorem aEqB_21 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl a = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem domainEqE {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl a ≫ (c.affine k).fromSpec) ≫ Y.hom = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl e) : a.comp (domainInProof_2 c k) = e :=
  aEqB_21 (by rw [specMapIdentity_2, specMapEqAffine_2, ← h, Category.assoc])

private theorem isUnitEqDomain {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl a ≫ (c.affine k).fromSpec = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (domainInProof_2 c k) = b.comp (domainInProof_2 c l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, singleIdentity⟩ := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.specMapIdentity (c.affine k) a
  obtain ⟨hl, evalIdentity⟩ := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.specMapIdentity (c.affine l) b
  refine ⟨?_, domainEqE c ?_, fun i => ?_⟩
  · rw [← singleIdentity, ← ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.valuationIffCoeff hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, specMapIdentity_2, specMapEqAffine_2, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← singleIdentity, ← singleIdentity, ← evalIdentity]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem evalIdentity_276 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (mvPolynomialDomain c O k p) =
      eval₂ ((a.comp (domainInProof_2 c k)).comp (algebraMap O K)) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem nonZeroDivisorsIdentity [IsFractionRing O K] (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ∈ nonZeroDivisors O ∧
      s * domainInProof_2 c k (algebraMap O K o) = mvPolynomialDomain c O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.specMapIdentity (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (domainInProof_2 c k) (c.ratio k) := by
    have := hp _ (domainInProof_2 c k) (Over.homMk (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl, ← specMapEqAffine_2])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, o.2, ?_⟩
    rw [eval₂_C, ← map_mul, mvPolynomialDomain, eval₂Hom_C, RingHom.comp_apply]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_mem ho ho', ?_⟩
    rw [map_add, map_mul (mvPolynomialDomain c O k) p', map_mul (mvPolynomialDomain c O k) q', ← hp, ← hq, eval₂_add]
    simp only [mvPolynomialDomain, eval₂Hom_C, RingHom.comp_apply, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, mvPolynomialDomain, eval₂Hom_X']
    ring

private theorem affineEqX (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

variable {c O} {I : Ideal (MvPolynomial ι O)} (M : ExplicitAbelianVarieties.IdealMvPolynomialSpaceProjData I)
  {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)} (hα : ∀ k, (α k).comp (M.pNeTotalDegree k) = mvPolynomialDomain c O k)
include hα

private theorem evalIdentity_97 (k : ι) (p : MvPolynomial ι O) : α k (M.pNeTotalDegree k p) = mvPolynomialDomain c O k p :=
  RingHom.congr_fun (hα k) p

private theorem ratioIdentity (k i : ι) : α k (M.pNeTotalDegree k (X i)) = c.ratio k i :=
  (evalIdentity_97 M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem domainIdentity (k : ι) (o : O) : α k (M.pNeTotalDegree k (C o)) = domainInProof_2 c k (algebraMap O K o) :=
  (evalIdentity_97 M hα k _).trans (eval₂Hom_C _ _ _)

private theorem isPullbackSpecMap [Nontrivial O] [IsFractionRing O K]
    (hkerImpl : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.pNeTotalDegree k (C o) * s = 0) (k : ι) :
    IsPullback (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (α k)) ((c.affine k).fromSpec ≫ Y.hom) (M.chartImpl k ≫ M.space.hom)
      (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (algebraMap O K)) := by
  rw [M.hChartEqSpecMap, ← specMapEqAffine_2]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.pNeTotalDegree k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (domainIdentity M hα k o).symm ▸
          (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho)).map (domainInProof_2 c k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := nonZeroDivisorsIdentity c O k s
        exact ⟨(M.pNeTotalDegree k q, ⟨_, o, ho, rfl⟩),
          (congrArg _ (domainIdentity M hα k o)).trans (h.trans (evalIdentity_97 M hα k q).symm)⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨o, ho, e⟩ := hkerImpl k (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨_, o, ho, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact e⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.pNeTotalDegree k).comp C)
    (domainInProof_2 c k) (RingHom.ext fun o => (domainIdentity M hα k o).symm) (nonZeroDivisors O))

private theorem affineEqSpecMap : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (α k) ≫ M.chartImpl k := by
  refine existsOpenCoverScheme _ (affineEqX c) _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := isUnitEqDomain c (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [domainIdentity M hα] using RingHom.congr_fun h1 (algebraMap O K o))
    fun i => by simpa [ratioIdentity M hα] using h2 i
  rwa [specMapIdentity_2, specMapIdentity_2, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (α k) ≫ M.chartImpl k)
include hj

private theorem chartEqDomain (k : ι) : j ⁻¹ᵁ (M.chartImpl k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := affineEqX c x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.chartImpl k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← ratioIdentity M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem isPullbackSpace [Nontrivial O] [IsFractionRing O K]
    (hkerImpl : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.pNeTotalDegree k (C o) * s = 0) :
    IsPullback j Y.hom M.space.hom (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (algebraMap O K)) :=
  isPullbackInProof M.chartImpl M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((chartEqDomain M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (isPullbackSpecMap M hα hkerImpl)

end MatrixLinearIndependentCondition

section Cubic
variable {O : Type} [CommRing O]

private theorem polynomialIsHomogeneous (W : WeierstrassCurve.Projective O) : W.polynomial.IsHomogeneous 3 := by
  have x := isHomogeneous_X O (0 : Fin 3)
  have y := isHomogeneous_X O (1 : Fin 3)
  have z := isHomogeneous_X O (2 : Fin 3)
  have c := fun a : O => isHomogeneous_C (Fin 3) a
  rw [WeierstrassCurve.Projective.polynomial]
  exact ((((y.pow 2).mul z).add ((((c _).mul x).mul y).mul z)).add (((c _).mul y).mul (z.pow 2))).sub
    ((((x.pow 3).add (((c _).mul (x.pow 2)).mul z)).add (((c _).mul x).mul (z.pow 2))).add ((c _).mul (z.pow 3)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem homogeneousComponentMemIdeal_2 {ι : Type} {f : MvPolynomial ι O} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ p ∈ Ideal.span {f}, ∀ n, homogeneousComponent n p ∈ Ideal.span {f} :=
  fun _ => homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span _ _ fun _ hx => ⟨d, (Set.mem_singleton_iff.1 hx) ▸ hf⟩)

private def valuationConditionIff {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι : Type} (c : OverSpecOpensData Y ι) : ExplicitAbelianVarieties.MatrixLinearIndependentCondition Y ι :=
  ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul, c.gen⟩

variable {K : snocLast} [Algebra O K] {A : OverSpecGrpGaloisData K} {c : OverSpecOpensData A.X (Fin 3)} {W : WeierstrassCurve.Projective O}

private theorem polynomialEqZero_9 (hA : IsUnitRelativeInequalityAtCondition A c (map (algebraMap O K) W.polynomial)) (k : Fin 3) :
    mvPolynomialDomain (valuationConditionIff c) O k W.polynomial = 0 := by
  obtain ⟨hk, e⟩ := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.specMapIdentity (c.existsDifferentiableOnMetric k) (RingHom.id _)
  let P : Pt A (domainInProof_2 (valuationConditionIff c) k) := Additive.ofMul (Over.homMk
    (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (RingHom.id _) ≫ (c.existsDifferentiableOnMetric k).fromSpec) ((Category.assoc _ _ _).trans
      ((congrArg (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (RingHom.id _) ≫ ·) (specMapEqAffine_2 (valuationConditionIff c) k).symm).trans
        ((specMapIdentity_2 (RingHom.id _) (domainInProof_2 (valuationConditionIff c) k)).symm.trans
          (congrArg GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (RingHom.id_comp _))))))
  have h1 : c.IsHomogeneousCoordsOf P.xIdentity_2 fun i => c.t k i :=
    ⟨k, hk, by simp only [c.one]; exact isUnit_one, fun i => by
      show c.t k i = c.t k k * _
      rw [c.one]
      exact (e _).symm.trans (one_mul _).symm⟩
  have := (hA _ (domainInProof_2 (valuationConditionIff c) k) (fun i => c.t k i) ⟨k, by simp only [c.one]; exact isUnit_one⟩).1 ⟨P, h1⟩
  exact (MvPolynomial.eval₂_map _ _ _ _).symm.trans this

private theorem algebraMapMemIdeal (hA : IsUnitRelativeInequalityAtCondition A c (map (algebraMap O K) W.polynomial)) (k : Fin 3)
    (p : MvPolynomial (Fin 3) O) (hp : mvPolynomialDomain (valuationConditionIff c) O k p = 0) :
    map (algebraMap O K) p ∈ Ideal.span {map (algebraMap O K) W.polynomial, X k - 1} := by
  let J : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {map (algebraMap O K) W.polynomial, X k - 1}
  let π : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ q, eval₂ (π.comp C) (fun i => π (X i)) q = π q := fun q =>
    (eval₂_comp_left π C X q).symm.trans (congrArg π (eval₂_eta q))
  have h1 : π (X k) = 1 :=
    (Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) |>.trans (map_one π)
  have u : IsUnit ((fun i => π (X i)) k) := by
    show IsUnit (π (X k))
    rw [h1]
    exact isUnit_one
  have hf : eval₂ (π.comp C) (fun i => π (X i)) (map (algebraMap O K) W.polynomial) = 0 :=
    (hπ _).trans ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨P, hP⟩ := (hA (MvPolynomial (Fin 3) K ⧸ J) (π.comp C) (fun i => π (X i)) ⟨k, u⟩).2 hf
  obtain ⟨hk, hy⟩ := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl c hP k
  have hk' := hk.2 u
  have r := ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.rep (c.existsDifferentiableOnMetric k) hk'
  have hc : (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk').comp (domainInProof_2 (valuationConditionIff c) k) = π.comp C :=
    domainEqE (valuationConditionIff c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  have eyImpl : (fun i => ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk' ((valuationConditionIff c).ratio k i)) = fun i => π (X i) := funext fun i => by
    have h4 : π (X i) = π (X k) * ev P.xIdentity_2 (c.U k) (c.t k i) := hy u i
    exact (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.optionEquivLeftEqAeval hk' _).symm.trans (h4.trans (by rw [h1]; exact one_mul _)).symm
  have h2 : eval₂ ((π.comp C).comp (algebraMap O K)) (fun i => π (X i)) p = 0 :=
    (congrArg₂ (fun φ g => eval₂ (φ.comp (algebraMap O K)) g p) hc eyImpl).symm.trans
      ((evalIdentity_276 (valuationConditionIff c) O (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk') p).symm.trans ((congrArg (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk') hp).trans (map_zero _)))
  have h3 := (MvPolynomial.eval₂_map (algebraMap O K) (fun i => π (X i)) (π.comp C) p).trans h2
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 ((hπ _).symm.trans h3)

omit [Algebra O K] in
private theorem mulMemIdeal_3 {F : Type} [Field F] [Algebra O F] [IsFractionRing O F] (k : Fin 3)
    (f p : MvPolynomial (Fin 3) O) (h : map (algebraMap O F) p ∈ Ideal.span {map (algebraMap O F) f, X k - 1}) :
    ∃ o ∈ nonZeroDivisors O, C o * p ∈ Ideal.span {f, X k - 1} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := O) (S := F)
  obtain ⟨⟨a', _, oneMemPow, hPrimrecSuccIdentity, rfl⟩, ha⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) a
  obtain ⟨⟨b', _, powBoundInProof, hPrimrecSuccIdentity_2, rfl⟩, hb⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) b
  have singleIdentity : map (algebraMap O F) a' = a * C (algebraMap O F oneMemPow) := by rw [← map_C]; exact ha.symm
  have evalIdentity : map (algebraMap O F) b' = b * C (algebraMap O F powBoundInProof) := by rw [← map_C]; exact hb.symm
  refine ⟨oneMemPow * powBoundInProof, mul_mem hPrimrecSuccIdentity hPrimrecSuccIdentity_2, ?_⟩
  have e : C (oneMemPow * powBoundInProof) * p = C powBoundInProof * a' * f + C oneMemPow * b' * (X k - 1) := by
    apply map_injective (algebraMap O F) (IsFractionRing.injective O F)
    simp only [map_mul, map_add, map_sub, map_C, map_X, map_one, singleIdentity, evalIdentity, ← hab]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem letIInProof_52 (hS : WeierstrassCurveProjectiveCondition) (hΔ : IsUnit W.Δ)
    (M : ExplicitAbelianVarieties.IdealMvPolynomialSpaceProjData (Ideal.span {W.polynomial})) (k : Fin 3) :
    letI := ((M.pNeTotalDegree k).comp C).toAlgebra; Algebra.Smooth O (M.ring k) := by
  letI := ((M.pNeTotalDegree k).comp C).toAlgebra
  let φ : MvPolynomial (Fin 3) O →ₐ[O] M.ring k := ⟨M.pNeTotalDegree k, fun _ => rfl⟩
  have surj : Function.Surjective φ := fun s =>
    let ⟨_, p, _, e⟩ := M.gEqInl k s
    ⟨p, e⟩
  have ker : RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_le (I := RingHom.ker φ)).2 ?_)
    · let J : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {W.polynomial, X k - 1}
      let π : MvPolynomial (Fin 3) O →+* MvPolynomial (Fin 3) O ⧸ J := Ideal.Quotient.mk J
      obtain ⟨β, hβ⟩ := M.lift k (MvPolynomial (Fin 3) O ⧸ J) π
        (((Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).trans (map_one π))
        fun q hq => (Ideal.Quotient.eq_zero_iff_mem (I := J)).2
          (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hq)
      have : π p = 0 := (RingHom.congr_fun hβ p).symm.trans ((congrArg β (RingHom.mem_ker.1 hp)).trans (map_zero β))
      exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 this
    · rintro q (rfl | rfl)
      · exact M.evalEqZero_6 k _ (Ideal.subset_span rfl)
      · show M.pNeTotalDegree k (X k - 1) = 0
        rw [map_sub, M.hOneIdentity_7, map_one, sub_self]
  exact hS O (M.ring k) W k φ hΔ surj ker

private theorem smoothRatFunc (hS : WeierstrassCurveProjectiveCondition) (hΔ : IsUnit W.Δ) (M : ExplicitAbelianVarieties.IdealMvPolynomialSpaceProjData (Ideal.span {W.polynomial}))
    (k : Fin 3) : Smooth (M.chartImpl k ≫ M.space.hom) := by
  rw [M.hChartEqSpecMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact letIInProof_52 hS hΔ M k

end Cubic

attribute [local instance] ExplicitAbelianVarieties.IdealMvPolynomialSpaceProjData.commRing

theorem flatLeCard : NumberFieldWeierstrassCurveCondition_94 := by
  intro K _ W A c hΔ hA
  obtain ⟨M⟩ := ExplicitAbelianVarieties.IdealMvPolynomialSpaceProjData.nonempty_of_isPushforward _ (homogeneousComponentMemIdeal_2 (polynomialIsHomogeneous W))
  have hvImpl : ∀ k, ∀ p ∈ Ideal.span {W.polynomial}, mvPolynomialDomain (valuationConditionIff c) (𝓞 K) k p = 0 := fun k _ hp =>
    (Ideal.span_le (I := RingHom.ker (mvPolynomialDomain (valuationConditionIff c) (𝓞 K) k))).2
      (Set.singleton_subset_iff.2 (polynomialEqZero_9 hA k)) hp
  choose α hα using fun k => M.lift k _ (mvPolynomialDomain (valuationConditionIff c) (𝓞 K) k) ((eval₂Hom_X' _ _ _).trans (c.one k)) (hvImpl k)
  obtain ⟨j, hj⟩ := affineEqSpecMap M hα
  have hkerImpl : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors (𝓞 K), M.pNeTotalDegree k (C o) * s = 0 := by
    intro k s hs
    obtain ⟨_, p, -, rfl⟩ := M.gEqInl k s
    obtain ⟨o, ho, hm⟩ := mulMemIdeal_3 k W.polynomial p
      (algebraMapMemIdeal hA k p ((evalIdentity_97 M hα k p).symm.trans hs))
    refine ⟨o, ho, ?_⟩
    rw [← map_mul]
    refine (Ideal.span_le (I := RingHom.ker (M.pNeTotalDegree k))).2 ?_ hm
    rintro q (rfl | rfl)
    · exact M.evalEqZero_6 k _ (Ideal.subset_span rfl)
    · show M.pNeTotalDegree k (X k - 1) = 0
      rw [map_sub, M.hOneIdentity_7, map_one, sub_self]
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (Fin 3) _ M.chartImpl M.cover
  have smooth : Smooth M.space.hom := IsZariskiLocalAtSource.of_openCover 𝒰 (smoothRatFunc Dual.mvPolynomialToRingHom_3 hΔ M)
  have hinj : ∀ k, Function.Injective (α k) := by
    intro k
    letI := ((M.pNeTotalDegree k).comp C).toAlgebra
    haveI := letIInProof_52 Dual.mvPolynomialToRingHom_3 hΔ M k
    refine (injective_iff_map_eq_zero (α k)).2 fun s hs => ?_
    obtain ⟨o, ho, heightOneSpectrum_6⟩ := hkerImpl k s hs
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors ho
      (show o • s = o • (0 : M.ring k) by rw [smul_zero, Algebra.smul_def]; exact heightOneSpectrum_6)
  have hred : IsReduced M.space.left := by
    haveI : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    haveI : ∀ k, _root_.IsReduced (M.ring k) := fun k => isReduced_of_injective (α k) (hinj k)
    haveI : ∀ k : Fin 3, IsReduced (𝒰.X k) := fun k =>
      (affine_isReduced_iff _).2 (show _root_.IsReduced (M.ring k) from inferInstance)
    exact (IsReduced.iff_of_openCover (X := M.space.left) 𝒰).2 this
  refine ⟨M, j, smooth, hred, isPullbackSpace M hα hj hkerImpl, ?_⟩
  rintro R _ e P y ⟨k, hk, hu, hy⟩
  have r : GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk) ≫ ((valuationConditionIff c).affine k).fromSpec = P.xIdentity_2 :=
    ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.rep ((valuationConditionIff c).affine k) hk
  have hc : (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk).comp (domainInProof_2 (valuationConditionIff c) k) = e :=
    domainEqE (valuationConditionIff c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  refine ⟨k, hu.unit, (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk).comp (α k), ?_, fun o => ?_, fun i => ?_⟩
  · calc P.xIdentity_2 ≫ j = (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk) ≫ ((valuationConditionIff c).affine k).fromSpec) ≫ j := by rw [r]
      _ = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk) ≫ (((valuationConditionIff c).affine k).fromSpec ≫ j) := Category.assoc     _ _ _
      _ = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk) ≫ (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (α k) ≫ M.chartImpl k) :=
        congrArg (fun g => GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk) ≫ g) (hj k)
      _ = GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl ((ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk).comp (α k)) ≫ M.chartImpl k := by
        exact ((congrArg (· ≫ M.chartImpl k) (specMapIdentity_2 (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk) (α k))).trans (Category.assoc       _ _ _)).symm
  · exact (congrArg (ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk) (domainIdentity M hα k o)).trans (RingHom.congr_fun hc _)
  · rw [hy i, IsUnit.unit_spec, ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.optionEquivLeftEqAeval hk]
    exact congrArg (y k * ChartsAndUniformization.IsIntegralHomIsFiniteIffLocallyOfTheory.linearMapAeval hk ·) (ratioIdentity M hα k i).symm

end Arithmetic.AbelianHeights.SmoothPlaces.NumberFieldWeierstrassCurveCondition_94

namespace Arithmetic.AbelianHeights.SmoothPlaces

theorem arithmeticAbelianHeights_147 : NumberFieldWeierstrassCurveCondition_94 := NumberFieldWeierstrassCurveCondition_94.flatLeCard

end Arithmetic.AbelianHeights.SmoothPlaces
