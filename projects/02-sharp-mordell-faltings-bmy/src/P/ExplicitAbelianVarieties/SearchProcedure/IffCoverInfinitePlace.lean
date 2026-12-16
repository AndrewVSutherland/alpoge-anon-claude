import P.ExplicitAbelianVarieties.ThetaHeightBounds.PIdentity

section

open ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitAbelianVarieties

open NumberField IntermediateField

section
variable {K : intermediateFieldInProof_5} [NumberField K] {g k m n : ℕ} {c : SpacePtsConditionCondition g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem iffAsIdealMulMemLeft {A : OverSpecGrpData K} (x : 𝓞 K) :
    (∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), ‖E.e (x : K)‖ = 1 → RangePointsCondition A w) ↔
    (∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 →
      RangePointsCondition A w) ∧
      ∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        RangePointsCondition A w := by
  simp only [normIffAsIdeal]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by
      simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

end

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix NumberField

variable {g k m n : ℕ} {K : intermediateFieldInProof_5}

private theorem injectiveInProof_259 :
    Function.Injective (valuationInteger : FactorialCarrier (Fin g) m → _) :=
  fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

private theorem xIdentity_203 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    {a : FactorialCarrier (Fin g) t}
    {x} (e : valuationInteger a = s • x) :
    ∃ b : FactorialCarrier (Fin g) r, valuationInteger b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) :
    ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v hvImpl using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext hvImpl)⟩

theorem SpacePtsConditionCondition.IsAdmissibleImpl.derivationIdentity [NumberField K] {c : SpacePtsConditionCondition g k m} (v : c.IsAdmissibleImpl K n) :
    ∃ (A : OverSpecGrpData K) (e : AlgebraicClosureCarrier →+* ℂ) (F : AlgebraicNumbersChartOpensComplex A e g) (Ω : _) (κ : ℂ),
      c.DenMinpolyCondition A ∧
      ValuationSubringRegularOnCondition F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, valuationInteger l = 0 → ∀ b,
        expInProof_6 Ω (explicitBounds_4 b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * denseInProof_2 g k → ∀ γ : explicitBoundsDimCondition K,
        (∀ P : AlgebraMapCarrier_2 A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, valuationInteger l = s • (valuationInteger a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, mvPowerSeriesPderiv, infinitePlaceInProof, table⟩ := v.evalIdentityLtOfLtOfLe
  have k₀ := v.ne_zero
  have M₀ : denseInProof_2 g k ≠ 0 := by
    unfold denseInProof_2 denseInProof
    positivity
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : nNeValuation (denseInProof_2 g k)
    (valuationInteger (0 : FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k))) = 0 :=
    (congrArg _ valueEqZero_64).trans (smul_zero _)
  have hy (b) : ExplicitAbelianVarieties.intermediateFieldInProof_3 8 Ω b = κ * e (c.intermediateFieldInProof_3 b) := by
    obtain ⟨b', q⟩ := valuationIntegerIdentity_3 (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, valuationIdentityIdentity_8 mvPowerSeriesPderiv, expDifferentiable, valueEqZero_102,
      zero_add, valuationIntegerIdentity b', q,
      show explicitBounds_2 ((2 * k) • valuationInteger b) = (2 * k) • explicitBounds_2
        (valuationInteger b) from map_nsmul (mkInProof g) _ _, ExplicitAbelianVarieties.intermediateFieldInProof_3,
        valuationIntegerIdentity]
    simp only [Complex.ofReal_zero, mul_zero, expEqOne, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  have hIntermediateFieldEqTable (b) : expInProof_6 Ω (explicitBounds_4 b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, valuationIdentityIdentity_8 mvPowerSeriesPderiv, expDifferentiable, valueEqZero_102, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, expEqOne, one_mul]
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotientAddGroupMk mvPowerSeriesPderiv k₀ (L := c.iffLinearIndependentSubmodule) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existsIsAlgebraic_2 infinitePlaceInProof M₀ (dvd_mul_right _ _) (fun b => by
    rw [show ExplicitAbelianVarieties.intermediateFieldInProof_3 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinitePlaceInProof]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.genInProof.trans (by
      simp only [c.iffCastNeZeroSym k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.existsIsThetaCastSmulEqNsmul
  have cone := @h.sumIff _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.existsToFunMapAdd
  have hValueIdentity_3 (l) {a} (q : 16 • a = nNeValuation (denseInProof_2 g k) (valuationInteger l)) :
    IdealSpanCondition e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have mvPolynomialEqZero_2 : IdealSpanCondition e c.origin (f 0) := by
    simpa only [origin, map_zero] using hValueIdentity_3 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : subgroupRingAut_2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, aMemIntermediateField, coord, overSpec⟩ := algebraicNumbersIff_3 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨mvPolynomialEqZero_2.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.mvPolynomialDistinct.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.mvPolynomialDistinct.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (AdditiveOverSpecCarrier.toFunAdditive A (i := algebraMap K AlgebraicClosureCarrier) e rfl) :=
    injectiveInProof_10 (IsAlgClosedValuationPrimesCondition.grpProper A) e rfl
  have rep (Q : AlgebraMapCarrier_2 A) : ∃ a, AdditiveOverSpecCarrier.toFunAdditive A e rfl Q = F.exp (T (P a)) :=
    ((F.parameterExp.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have xLeAdd_2 {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * denseInProof_2 g k) (l x)
    (hl : valuationInteger l = s • x) : ∃ R : AlgebraMapCarrier_2 A,
      AdditiveOverSpecCarrier.toFunAdditive A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • mkInProof g x))) ∧
        ∀ γ : explicitBoundsDimCondition K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (denseInProof_2 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := hValueIdentity_3 l (a := (r : ℝ)⁻¹ • mkInProof g x) (by
      rw [nNeValuation, hl, show explicitBounds_2 (_ • x) = _ • mkInProof g x from map_nsmul (mkInProof g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (aMemIntermediateField _ _ y).imp fun R hR => ⟨hR, fun γ => overSpec R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : FinInProof (Fin g)) :
    r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 mvPolynomialEqZero_2, fun y => ?_⟩,
    ⟨mvPowerSeriesPderiv, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, infinitePlaceInProof,
    fun l hl => injectiveInProof_259 (hl.trans rfl : valuationInteger l = valuationInteger 0) ▸ hIntermediateFieldEqTable,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun xIdentity_26 Q hQ => ?_⟩⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have formsImpl (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.formsImpl, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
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
    exact addSubgroupIff_7.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := addSubgroupIff_7.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := xLeAdd_2 r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.iffLinearIndependentSubmodule, ∃ R : AlgebraMapCarrier_2 A,
        AdditiveOverSpecCarrier.toFunAdditive A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • mkInProof g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ :=
          valuationIntegerIdentity_2 (m := r * k) (valuationInteger a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show valuationInteger (0 : FactorialCarrier (Fin g) (r * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ := valuationIntegerIdentity_3 (s := s) (t := 16 * k * denseInProof_2 g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := xLeAdd_2 r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (xIdentity_26 l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem SpacePtsConditionCondition.IsAdmissibleImpl.iffCoverInfinitePlace {K : intermediateFieldInProof_5} [NumberField K] {g k m n : ℕ}
    {c : SpacePtsConditionCondition g k m} (v : c.IsAdmissibleImpl K n)
    (nine : 9 ∣ k) (mvPolynomialDistinct : ∀ B : OverSpecGrpData K, topologicalKrullDimUnbotD B = g → c.DenMinpolyCondition B →
      TableCondition B) {A : OverSpecGrpData K} (d : c.DenMinpolyCondition A)
    (x : 𝓞 K) : c.AlgebraicNumbersDistIdentityTable K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        RangePointsCondition A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, infinitePlaceInProof, table, xIdentity_26⟩ := v.derivationIdentity
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have hSubIdentity_6 : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * denseInProof_2 g (9 * k)) := ⟨by simp [denseInProof_2, denseInProof, k₀]⟩
  choose u hu using valuationIntegerIdentity_3 (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : IdealSpanCondition e (fun b => c.table 0 (u b)) (ExplicitAbelianVarieties.intermediateFieldInProof_3 9 Ω) :=
    ⟨κ, infinitePlaceInProof, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (expInProof_6 Ω) ?_) (table 0 rfl (u b))
    rw [valuationIntegerIdentity (u b), hu,
      show explicitBounds_2 ((16 * k) • valuationInteger b) = (16 * k) • explicitBounds_2
      (valuationInteger b) from map_nsmul (mkInProof g) _ _, valuationIntegerIdentity]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : RangePointsCondition A w ↔ RangePointsCondition B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(isomorphicInProof b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).mapNsmulMapZero,
      (isomorphicInProof a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).mapNsmulMapZero⟩
  have good {w : heightOneSpectrum_2 K} (E : CharZeroIsAlgClosedCondition_7 w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) :=
    (iso w).trans
    (F.pIdentity_21 k₀ cover rep (mvPolynomialDistinct B F.dim_eq d') fun o =>
      (normIffAsIdeal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [AsIdealCondition] using o)))
  have three := xIdentity_26 3 (16 * denseInProof_2 g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * denseInProof g (16 * (9 * k))), by
      rw [denseInProof_2]; ring⟩)
  have lift {a : FactorialCarrier (Fin g) (16 * (9 * k))} {t} (h : valuationInteger a = (16 * k) • t) :
    ∃ b, u b = a ∧ valuationInteger b = t :=
    (xIdentity_203 (r := 9) s₀ (by ring) h).imp fun b q => ⟨injectiveInProof_259 (by
      rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (normIffAsIdeal E' _).2 ((normIffAsIdeal E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j =>
      h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ :=
      h.distIdentity_20 0 rfl (u a) (u b) ⟨_, hSubIdentity_6 ▸ hu a⟩ ⟨_, hSubIdentity_6 ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ :=
      lift (t := valuationInteger b + 3 • t) (by
        rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : CharZeroIsAlgClosedCondition_7 (PlaceImpl.heightOneSpectrum_5 (ι.comp (algebraMap K AlgebraicClosureCarrier))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := injectiveInProof_259 hl
  obtain ⟨a, rfl, -⟩ := lift (hSubIdentity_6 ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (hSubIdentity_6 ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end ExplicitAbelianVarieties

end
