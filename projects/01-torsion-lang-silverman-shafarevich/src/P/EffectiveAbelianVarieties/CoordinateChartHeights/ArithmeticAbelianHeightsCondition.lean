import P.EffectiveAbelianVarieties.CoordinateChartHeights.ToLexCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.IffLinearIndependentSubmodule
import P.EffectiveAbelianVarieties.CoordinateChartHeights.Isomorphic2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix GaloisIsCommMonObjOfIsProperOfTheory

variable {g k m n : ℕ} {K : snocLast}

def SpacePtsConditionCondition.ArithmeticAbelianHeightsCondition_2 (c : SpacePtsConditionCondition g k m) (γ : RingAut AlgebraicNumbers) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, up l = (4 * denseInProof_2 g k) • (up a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem SpacePtsConditionCondition.IsAdmissibleImpl.existsDim [NumberField K] {c : SpacePtsConditionCondition g k m} (v : c.IsAdmissibleImpl K n) :
    ∃ A : OverSpecGrpGaloisData K, dim A = g ∧ c.DenMinpolyCondition A ∧ ∀ w, ¬ Dv w 2 → (MvPolynomialSubtypeCondition A w ↔
      ∀ E : RankMatrixCondition w, ToLexCondition_3 E.e c.intermediateFieldInProof_3 ∧ ∀ s : DualCondition K, SubalgebraMatrixCondition E.e 1 s.1 → c.ArithmeticAbelianHeightsCondition_2 s.1) := by
  obtain ⟨e, Ω, κ, mvPowerSeriesPderiv, infinitePlaceInProof, table⟩ := v.evalIdentityLtOfLtOfLe
  have k₀ := v.ne_zero
  have M₀ : denseInProof_2 g k ≠ 0 := by
    unfold denseInProof_2 denseInProof
    positivity
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : nNeValuation (denseInProof_2 g k) (up (0 : toLexInProof (Fin g) (16 * k * denseInProof_2 g k))) = 0 :=
    (congrArg _ valueEqZero_40).trans (smul_zero _)
  have hy (b) : ExplicitAbelianVarieties.intermediateFieldInProof_3 8 Ω b = κ * e (c.intermediateFieldInProof_3 b) := by
    obtain ⟨b', q⟩ := existsMulLtMulOfPosLeftBotLt (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, valuationIdentityEqIntermediate mvPowerSeriesPderiv, algebraicIndependentEqZero, symEqZero, zero_add, wittVectorIdentity b', q,
      show weierstrassPIdentity ((2 * k) • up b) = (2 * k) • weierstrassPIdentity (up b) from map_nsmul (mkInProof g) _ _, ExplicitAbelianVarieties.intermediateFieldInProof_3, wittVectorIdentity]
    simp only [Complex.ofReal_zero, mul_zero, oneIdentity, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotientAddGroupMk mvPowerSeriesPderiv k₀ (L := c.iffLinearIndependentSubmodule) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existsIsAlgebraic_2 infinitePlaceInProof M₀ (dvd_mul_right _ _) (fun b => by
    rw [show ExplicitAbelianVarieties.intermediateFieldInProof_3 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinitePlaceInProof]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.genInProof.trans (by
      simp only [c.iffCastNeZeroSym k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.existsIsThetaCastSmulEqNsmul
  have cone := @h.sumIff _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  have hValueIdentity_3 (l) {a} (q : 16 • a = nNeValuation (denseInProof_2 g k) (up l)) : IdealSpanCondition e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have mvPolynomialEqZero_2 : IdealSpanCondition e c.origin (f 0) := by
    simpa only [origin, map_zero] using hValueIdentity_3 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, aMemIntermediateField, coord, overSpec⟩ := algebraicNumbersIff_3 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨mvPolynomialEqZero_2.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.mvPolynomialDistinct.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.mvPolynomialDistinct.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (Pt.map A (i := algebraMap K AlgebraicNumbers) e rfl) := AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A) e rfl
  have rep (Q : MatrixMvPolynomialMatrixZeroLocus A) : ∃ a, Pt.map A e rfl Q = F.exp (T (P a)) :=
    ((F.parameterExp.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have xLeAdd_2 (l x) (hl : up l = (4 * denseInProof_2 g k) • x) : ∃ R : MatrixMvPolynomialMatrixZeroLocus A,
      Pt.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • mkInProof g x))) ∧ ∀ γ : DualCondition K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (denseInProof_2 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := hValueIdentity_3 l (a := (4 : ℝ)⁻¹ • mkInProof g x) (by
      rw [nNeValuation, hl, show weierstrassPIdentity (_ • x) = _ • mkInProof g x from map_nsmul (mkInProof g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (aMemIntermediateField _ _ y).imp fun R hR => ⟨hR, fun γ => overSpec R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 mvPolynomialEqZero_2, fun y => ?_⟩, fun w odd =>
    (F.abelianVarietyIff_2 k₀ ⟨mvPowerSeriesPderiv, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ, infinitePlaceInProof, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun xIdentity_26 Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have formsImpl (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.formsImpl, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (formsImpl y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (formsImpl y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : IdealSpanCondition e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (aMemIntermediateField _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact addSubgroupIff_8.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := addSubgroupIff_8.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := xLeAdd_2 l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.iffLinearIndependentSubmodule, ∃ R : MatrixMvPolynomialMatrixZeroLocus A,
        Pt.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • mkInProof g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ := polynomialIdentity (m := 4 * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : toLexInProof (Fin g) (4 * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := existsMulLtMulOfPosLeftBotLt (s := 4 * denseInProof_2 g k) (t := 16 * k * denseInProof_2 g k) (by positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := xLeAdd_2 l _ hl
        refine ⟨R, ?_, (iff γ).2 (xIdentity_26 l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • mkInProof g u = k • mkInProof g u by module,
            (ker _).2 ((mem (k • mkInProof g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem IsomorphicImpl.mapNsmulMapZero {A B : OverSpecGrpGaloisData K} (i : IsomorphicImpl A B) {w : MatrixSubmoduleArithmeticAction K} (h : MvPolynomialSubtypeCondition B w) : MvPolynomialSubtypeCondition A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg Pt.hom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change specInProof_8 _ (algebraicNumbersEqAlgebraMap γ) ≫ (φ P).hom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem SpacePtsConditionCondition.IsAdmissibleImpl.abelianVarietyIff_2 [NumberField K] {c : SpacePtsConditionCondition g k m} (v : c.IsAdmissibleImpl K n) {A : OverSpecGrpGaloisData K}
    (d : c.DenMinpolyCondition A) (w : MatrixSubmoduleArithmeticAction K) (h : ¬ Dv w 2) : MvPolynomialSubtypeCondition A w ↔
      ∀ E : RankMatrixCondition w, ToLexCondition_3 E.e c.intermediateFieldInProof_3 ∧ ∀ s : DualCondition K, SubalgebraMatrixCondition E.e 1 s.1 → c.ArithmeticAbelianHeightsCondition_2 s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.existsDim
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(isomorphicInProof b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).mapNsmulMapZero,
    (isomorphicInProof a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).mapNsmulMapZero⟩ (good w h)

end ExplicitAbelianVarieties
