import P.EffectiveAbelianVarieties.CoordinateChartHeights.QuotientAddGroupMk
import P.EffectiveAbelianVarieties.CoordinateChartHeights.AlgebraicNumbersIff

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix GaloisIsCommMonObjOfIsProperOfTheory

variable {g k m n : ℕ} {K : snocLast}

theorem addSubgroupIff_8 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ addSubgroupInProof_3 Ω ↔ ∃ l, mapsToIdentity Ω (weierstrassPIdentity l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      mapsToIdentity Ω (weierstrassPIdentity (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [mapsToIdentity, weierstrassPIdentity, ofRealIdentity, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hvImpl⟩ => ⟨_, (e v).symm.trans hvImpl⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem existsMulLtMulOfPosLeftBotLt {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t) (b : toLexInProof (Fin g) r) :
    ∃ b' : toLexInProof (Fin g) t, up b' = s • up b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [up, f]⟩

namespace SpacePtsConditionCondition
variable (c : SpacePtsConditionCondition g k m)

def iffLinearIndependentSubmodule : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := .closure {x | ∃ a ∈ c.classes, ∃ t, x = up a + k • t}

theorem iffCastNeZeroSym (k₀ : k ≠ 0) (b : toLexInProof (Fin g) (16 * k)) :
    c.ClassesCondition b ↔ DetIdentityCondition (c.iffLinearIndependentSubmodule.map (mkInProof g)) ((16 : ℝ) • mvPolynomialEqAeval b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, sym ((16 : ℝ) • mvPolynomialEqAeval b) (mkInProof g l) = z) ↔ (k : ℤ) ∣ (up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1 := by
    rw [wittVectorIdentity, smul_smul, symIdentity, show mkInProof g l = weierstrassPIdentity l from rfl, symEqSub,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q => simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p => simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end SpacePtsConditionCondition

theorem infinitePlaceTable (good : NumberFieldAlgebraicNumbersCondition_4) : NumberFieldIsAdmissibleCondition_2 := by
  intro g k m c K _ n hn v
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
  have hy (b) : intermediateFieldInProof_3 8 Ω b = κ * e (c.intermediateFieldInProof_3 b) := by
    obtain ⟨b', q⟩ := existsMulLtMulOfPosLeftBotLt (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, valuationIdentityEqIntermediate mvPowerSeriesPderiv, algebraicIndependentEqZero, symEqZero, zero_add, wittVectorIdentity b', q,
      show weierstrassPIdentity ((2 * k) • up b) = (2 * k) • weierstrassPIdentity (up b) from map_nsmul (mkInProof g) _ _, intermediateFieldInProof_3, wittVectorIdentity]
    simp only [Complex.ofReal_zero, mul_zero, oneIdentity, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotientAddGroupMk mvPowerSeriesPderiv k₀ (L := c.iffLinearIndependentSubmodule) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existsIsAlgebraic_2 infinitePlaceInProof M₀ (dvd_mul_right _ _) (fun b => by
    rw [show intermediateFieldInProof_3 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinitePlaceInProof]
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
  refine ⟨A, (good K A e g F Ω k n c.intermediateFieldInProof_3 hn k₀ ⟨mvPowerSeriesPderiv, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_,
    fun z q => ?_⟩ ⟨κ, infinitePlaceInProof, funext hy⟩).2 ⟨v.distIdentity_20, fun w E γ Q hp hγ hQ => ?_⟩, ch,
    (coord 0 _ 0 (by simp)).2 mvPolynomialEqZero_2, fun y => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact addSubgroupIff_8.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := addSubgroupIff_8.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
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
        have M₁ : (denseInProof_2 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
        have y := hValueIdentity_3 l (a := (4 : ℝ)⁻¹ • mkInProof g (up r)) (by
          rw [nNeValuation, hl, show weierstrassPIdentity (_ • up r) = _ • mkInProof g (up r) from map_nsmul (mkInProof g) _ _]
          match_scalars
          field_simp
          norm_num)
        obtain ⟨R, hR⟩ := aMemIntermediateField _ _ y
        refine ⟨R, ?_, (overSpec R _ γ ((coord R _ _ hR).2 y)).2 fun i j => v.formallyUnramifiedLocalization l a ha (t - 4 • u) ?_ i j
          E.p E.e γ.1 hp hγ⟩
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

end ExplicitAbelianVarieties
