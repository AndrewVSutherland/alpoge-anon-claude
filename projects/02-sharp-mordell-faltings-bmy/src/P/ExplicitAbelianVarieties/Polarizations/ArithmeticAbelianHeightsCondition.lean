import P.ExplicitAbelianVarieties.Polarizations.IffLinearIndependentSubmodule
import P.ExplicitAbelianVarieties.Polarizations.NumberFieldDiscrDivisibility

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix NumberField IntermediateField

def PrimeAlgebraicNumbersCondition_3 (δ u : AlgebraicClosureCarrier) (v : Set AlgebraicClosureCarrier) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def PrimeAlgebraicNumbersCondition_4 (K : intermediateFieldInProof_5) (δ z : AlgebraicClosureCarrier) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p) (γ : explicitBoundsDimCondition K),
  ‖ι δ‖ = 1 → ExplicitBoundsDimConditionCondition ι 1 γ.1 → γ.1 z = z

structure SpacePtsConditionCondition.AlgebraicNumbersFixedClassesPadic {g k m : ℕ} (c : SpacePtsConditionCondition g k m) (K : intermediateFieldInProof_5) (δ : AlgebraicClosureCarrier) :
    Prop where
  distIdentity_20 : ∀ a b : FactorialCarrier (Fin g) 8, PrimeAlgebraicNumbersCondition_3 δ (c.intermediateFieldInProof_3 a) (c.intermediateFieldInProof_3 '' {b' | ∃ t,
    valuationInteger b' = valuationInteger b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    valuationInteger l = (4 * denseInProof_2 g k) • (valuationInteger a + k • t) →
    ∀ i j, PrimeAlgebraicNumbersCondition_4 K δ (c.value i l / c.value j l)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

def ToLexCondition_3 {p g : ℕ} [Fact p.Prime] (ι : algebraicClosureInProof →+* PadicAlgCl p) (y : FactorialCarrier (Fin g) 8 →
    algebraicClosureInProof) : Prop :=
  ∀ a b : FactorialCarrier (Fin g) 8, ∃ b' t, valuationInteger b' = valuationInteger b + 2 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

private theorem normIff_12 {p g : ℕ} [Fact p.Prime] {ι : algebraicClosureInProof →+* PadicAlgCl p}
    {y : FactorialCarrier (Fin g) 8 → algebraicClosureInProof} : ToLexCondition_3 ι y ↔
    ∀ b : FactorialCarrier (Fin g) 8, ∃ b',
      (∃ l, 4 • (explicitBounds_4 b' - explicitBounds_4 b) = explicitBounds_2 l) ∧ y b' ≠ 0 ∧ ∀ a,
      ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have isOpenMemTarget (b b' : FactorialCarrier (Fin g) 8) (t) :
    valuationInteger b' = valuationInteger b + 2 • t ↔
    4 • (explicitBounds_4 b' - explicitBounds_4 b) = explicitBounds_2 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (isOpenMemTarget b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (isOpenMemTarget b c t).2 q, z, le a⟩

theorem AlgebraicNumbersChartOpensComplex.abelianVarietyIff_2 {K : intermediateFieldAlgebraicClosure_2} [NumberField K] {A : OverSpecGrpData K}
    {e : algebraicClosureInProof →+* ℂ} {g k : ℕ}
    (F : AlgebraicNumbersChartOpensComplex A e g) {Ω} {y : FactorialCarrier (Fin g) 8 →
      algebraicClosureInProof} (k₀ : k ≠ 0) (cover : ValuationSubringRegularOnCondition F.exp.ker Ω k)
    (rep : IdealSpanCondition e y (intermediateFieldInProof_3 8 Ω)) {w : heightOneSpectrum_2 K} (odd : ¬ AsIdealCondition w 2) :
    RangePointsCondition A w ↔ ∀ E : CharZeroIsAlgClosedCondition_7 w, ToLexCondition_3 E.e y ∧ ∀ s : explicitBoundsDimCondition K,
      ExplicitBoundsDimConditionCondition E.e 1 s.1 →
      ∀ P : AlgebraMapCarrier_2 A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinitePlaceInProof, hy⟩ := rep
  simp only [normIff_12]
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨P, hP⟩ := s.existsToFunMapAdd
  let j : FinInProof (Fin g) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure (IsAlgClosedValuationPrimesCondition.grpProper A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ explicitBounds_3 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_5 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact addSubgroupIff_4.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (IsAlgClosedValuationPrimesCondition.inlEqFromCols_2 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := addSubgroupIff_4.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (IsAlgClosedValuationPrimesCondition.inlEqFromCols_2 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, N₀, hj⟩ hε
  have point (c : FactorialCarrier (Fin g) 8) :
    explicitBounds_6 (explicitBounds_9 c) = explicitBounds_4 c := by
      ext <;> simp [explicitBounds_4, explicitBounds_6, explicitBounds_9]
  have value (c) : κ * e (y c) = X.c * e (X.θ (explicitBounds_9 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.minpolyIdentity.polynomialMvPolynomial (explicitBounds_9 c) :)
  have c₀ : X.c ≠ 0 := (algebraicClosureNeZero X.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have isOpenMemTarget (c c' : FactorialCarrier (Fin g) 8) :
    4 • (explicitBounds_9 c' - explicitBounds_9 c) ∈ submoduleInProof_55 _ ↔ ∃ l,
    4 • (explicitBounds_4 c' - explicitBounds_4 c) = explicitBounds_2 l := by
    rw [submoduleIff_10,
      show explicitBounds_6 (4 • (explicitBounds_9 c' - explicitBounds_9 c)) = 4 • (explicitBounds_4
      c' - explicitBounds_4 c) by
        ext <;> simp [explicitBounds_4, explicitBounds_6, explicitBounds_9]]
  have natDegreeBound (E : CharZeroIsAlgClosedCondition_7 w) (m : ℕ) : AsIdealCondition w m ↔ E.p ∣ m :=
    (SubalgebraValuationCondition.iffAboveAlgebraicClosure ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : CharZeroIsAlgClosedCondition_7 w) :=
    iffPrimeOut (ι := E.e) b (fun q => odd ((natDegreeBound E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c =>
    ((h E).1 c).imp fun c' q =>
    ⟨(isOpenMemTarget c c').2 q.1, normDistinct _ infinitePlaceInProof value q.2⟩⟩ γ f m R fun d => o ((natDegreeBound E m).2 d)⟩
  obtain ⟨four, valuationDistinct_8⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((natDegreeBound E m).1 d)
  exact ⟨fun c => (valuationDistinct_8 c).imp fun c' q =>
    ⟨(isOpenMemTarget c c').1 q.1, normDistinct E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g k m n : ℕ} {K : intermediateFieldInProof_5}

def SpacePtsConditionCondition.ArithmeticAbelianHeightsCondition_2 (c : SpacePtsConditionCondition g k m) (γ : RingAut AlgebraicClosureCarrier) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, valuationInteger l = (4 * denseInProof_2 g k) • (valuationInteger a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem SpacePtsConditionCondition.IsAdmissibleImpl.existsDim [NumberField K] {c : SpacePtsConditionCondition g k m} (v : c.IsAdmissibleImpl K n) :
    ∃ A : OverSpecGrpData K, topologicalKrullDimUnbotD A = g ∧ c.DenMinpolyCondition A ∧ ∀ w, ¬ AsIdealCondition w 2 →
      (RangePointsCondition A w ↔
      ∀ E : CharZeroIsAlgClosedCondition_7 w, ToLexCondition_3 E.e c.intermediateFieldInProof_3 ∧ ∀ s : explicitBoundsDimCondition K, ExplicitBoundsDimConditionCondition E.e 1 s.1 →
        c.ArithmeticAbelianHeightsCondition_2 s.1) := by
  obtain ⟨e, Ω, κ, mvPowerSeriesPderiv, infinitePlaceInProof, table⟩ := v.evalIdentityLtOfLtOfLe
  have k₀ := v.ne_zero
  have M₀ : denseInProof_2 g k ≠ 0 := by
    unfold denseInProof_2 denseInProof
    positivity
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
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
  have xLeAdd_2 (l x) (hl : valuationInteger l = (4 * denseInProof_2 g k) • x) : ∃ R : AlgebraMapCarrier_2 A,
      AdditiveOverSpecCarrier.toFunAdditive A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • mkInProof g x))) ∧
        ∀ γ : explicitBoundsDimCondition K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (denseInProof_2 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := hValueIdentity_3 l (a := (4 : ℝ)⁻¹ • mkInProof g x) (by
      rw [nNeValuation, hl, show explicitBounds_2 (_ • x) = _ • mkInProof g x from map_nsmul (mkInProof g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (aMemIntermediateField _ _ y).imp fun R hR => ⟨hR, fun γ => overSpec R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 mvPolynomialEqZero_2, fun y => ?_⟩, fun w odd =>
    (F.abelianVarietyIff_2 k₀ ⟨mvPowerSeriesPderiv, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ,
      infinitePlaceInProof, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun xIdentity_26 Q hQ => ?_⟩))⟩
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
  · obtain ⟨R, hR, iff⟩ := xLeAdd_2 l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : FinInProof (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.iffLinearIndependentSubmodule, ∃ R : AlgebraMapCarrier_2 A,
        AdditiveOverSpecCarrier.toFunAdditive A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • mkInProof g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ :=
          valuationIntegerIdentity_2 (m := 4 * k) (valuationInteger a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show valuationInteger (0 : FactorialCarrier (Fin g) (4 * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ :=
          valuationIntegerIdentity_3 (s := 4 * denseInProof_2 g k) (t := 16 * k * denseInProof_2 g k) (by
            positivity)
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
theorem IsomorphicImpl.mapNsmulMapZero {A B : OverSpecGrpData K} (i : IsomorphicImpl A B) {w : heightOneSpectrum_2 K}
    (h : RangePointsCondition B w) : RangePointsCondition A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg AdditiveOverSpecCarrier.overSpec_3 (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change overSpec_7 _ (algebraMapIdentity_65 γ) ≫ (φ P).overSpec_3 = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem SpacePtsConditionCondition.IsAdmissibleImpl.abelianVarietyIff_2 [NumberField K] {c : SpacePtsConditionCondition g k m} (v : c.IsAdmissibleImpl K n)
    {A : OverSpecGrpData K}
    (d : c.DenMinpolyCondition A) (w : heightOneSpectrum_2 K) (h : ¬ AsIdealCondition w 2) : RangePointsCondition A w ↔
      ∀ E : CharZeroIsAlgClosedCondition_7 w, ToLexCondition_3 E.e c.intermediateFieldInProof_3 ∧ ∀ s : explicitBoundsDimCondition K, ExplicitBoundsDimConditionCondition E.e 1 s.1 →
        c.ArithmeticAbelianHeightsCondition_2 s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.existsDim
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(isomorphicInProof b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).mapNsmulMapZero,
    (isomorphicInProof a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).mapNsmulMapZero⟩ (good w h)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitAbelianVarieties

open NumberField IntermediateField

section
variable {K : intermediateFieldInProof_5} [NumberField K] {g k m n : ℕ} {c : SpacePtsConditionCondition g k m}
    {A : OverSpecGrpData K}

omit [NumberField K] in
theorem normIffAsIdeal {w : heightOneSpectrum_2 K} (E : CharZeroIsAlgClosedCondition_7 w) (x : 𝓞 K) :
    ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge,
    le_antisymm (PlaceImpl.normLeOneInProof (E.e.comp (algebraMap K AlgebraicClosureCarrier)) x)⟩

theorem SpacePtsConditionCondition.IsAdmissibleImpl.abelianVarietyIff (v : c.IsAdmissibleImpl K n) (d : c.DenMinpolyCondition A) (x : 𝓞 K) :
    c.AlgebraicNumbersFixedClassesPadic K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w),
      ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → RangePointsCondition A w := by
  have odd {w : heightOneSpectrum_2 K} (E : CharZeroIsAlgClosedCondition_7 w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) :
    ¬ AsIdealCondition w 2 := fun o =>
    (normIffAsIdeal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [AsIdealCondition] using o))
  refine ⟨fun h w E u => (v.abelianVarietyIff_2 d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (normIffAsIdeal E' _).2 ((normIffAsIdeal E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.distIdentity_20 a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : CharZeroIsAlgClosedCondition_7 (PlaceImpl.heightOneSpectrum_5 (ι.comp (algebraMap K AlgebraicClosureCarrier))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (v.abelianVarietyIff_2 d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

end ExplicitAbelianVarieties

end
