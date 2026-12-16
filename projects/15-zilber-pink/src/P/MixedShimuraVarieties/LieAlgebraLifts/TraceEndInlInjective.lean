import P.MixedShimuraVarieties.LieAlgebraLifts.SubMemSubmodule

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem analyticAtGtMvPolynomial_2 {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → κ → ℂ} {w : E}
    (h : ∀ i, AnalyticAt ℂ (fun w => f w i) w) (P : MvPolynomial κ ℂ) : AnalyticAt ℂ (fun w => eval (f w) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (h i)
theorem continuousOnGt_3 (b1Impl : B1Impl) (M : ℕ) (k : elimAddCases g r M) : ContinuousOn (fun T => co M T k) (detEqUniv g r) :=
  fun T h => (((b1Impl g r).1 T h).2.2.1 _).continuousAt.continuousWithinAt
theorem algebraicNumbers_5 (k3 : F.subgroupInProof_7) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.AlgebraicNumbersImpl}) : F.MvPolynomialIsHomogeneousCondition_9 θ F.AlgebraicNumbersImpl W :=
  (k3 _ _ W θ).2 F.AlgebraicNumbersImpl W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.AlgebraicNumbersImpl} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))
theorem evalEqZero_42 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.detLog X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) : θ b c₀ ≠ 0 ∧ ∀ P, Over K P → eval (F.totalDegreeEqAeval θ c₀ b) P = 0 → eval (F.totalDegreeEqAeval θ c₀ a) P = 0 := by
  have hb : θ b c₀ ≠ 0 := fun e => ha (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, overMvPolynomial K c₀, rfl⟩ (by simpa using e))
  refine ⟨hb, fun P o e => ?_⟩
  obtain ⟨n, Q, q1Impl, q2Impl, q3Impl⟩ := evalDistinct_2 o c₀
  exact (mul_eq_zero.1 ((q3Impl _ ha).symm.trans (h.2 _ ⟨n, Q, q1Impl, q2Impl, rfl⟩
    ((q3Impl _ hb).trans (mul_eq_zero_of_right _ e))))).resolve_left (pow_ne_zero _ ha)
theorem evalEqZero_38 {A κ ι : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.detLog X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) (j : ι → κ) {P : MvPolynomial ι ℂ} (o : Over K P) (e : eval (fun i => θ b (j i) / θ b c₀) P = 0) :
    eval (fun i => θ a (j i) / θ a c₀) P = 0 :=
  (eval_rename j (F.totalDegreeEqAeval θ c₀ a) P).symm.trans
    ((evalEqZero_42 h ha).2 _ (overMvPolynomial_3 o j) ((eval_rename j (F.totalDegreeEqAeval θ c₀ b) P).trans e))
theorem evalIdentity_114 {κ : Type} (P : MvPolynomial κ ℂ) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) P = 0) := by
  obtain ⟨n, Q, q1Impl, -, q3Impl⟩ := evalDistinct_2 (K := ⊤) (P := P) (fun _ => trivial) c₀
  refine ⟨_, _, (isHomogeneous_X _ c₀).mul q1Impl, fun x => ?_⟩
  by_cases h : x c₀ = 0
  · simp [h]
  · simp [h, q3Impl x h]

variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b1Impl : B1Impl) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}
include l b1Impl in
theorem existsDifferentiableOnMetric (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {𝔥 : Lie (g + r)} {T : Pt (g + r)} (n : SubSubmoduleCondition 𝔥 T) {c₀ : elimAddCases g r M}
    (h0 : co M T c₀ ≠ 0) {m : ℕ} (e : minpolyIdentity 𝔥 T = m) : ∃ (Ψ : (Fin m → ℂ) → elimAddCases g r M → ℂ) (ρ : ℝ), 0 < ρ ∧
      Ψ 0 = F.totalDegreeEqAeval (co M) c₀ T ∧ DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ F.totalDegreeEqAeval (co M) c₀ '' {x ∈ submoduleSubmodule 𝔥 T | co M x c₀ ≠ 0} := by
  subst e
  obtain ⟨D, Φ, Ξ, h⟩ := l.conjInProof_9 g r 𝔥 T n
  obtain ⟨op, -, z, e0, im⟩ := h.op
  have mem : ∀ w ∈ D, Φ w ∈ submoduleSubmodule 𝔥 T := fun w a => im.le ⟨w, a, rfl⟩
  have analyticAtGtPolynomial : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w a =>
    analyticAtGtMatrix b1Impl (fun i j => h.analyticAtGtPolynomial i j w a) (mem w a).1 M
  have ev : ∀ᶠ w in 𝓝 0, w ∈ D ∧ co M (Φ w) c₀ ≠ 0 :=
    Eventually.and (op.mem_nhds z) ((analyticAtGtPolynomial 0 z c₀).continuousAt.eventually_ne (by rwa [e0]))
  obtain ⟨ρ, ackBound_4, hρ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have differentiableOnGtEval : ∀ w ∈ Metric.ball 0 ρ, DifferentiableAt ℂ (fun w => F.totalDegreeEqAeval (co M) c₀ (Φ w)) w := fun w a =>
    differentiableAt_pi.2 fun i => ((analyticAtGtPolynomial w (hρ w a).1 i).div (analyticAtGtPolynomial w (hρ w a).1 c₀) (hρ w a).2).differentiableAt
  refine ⟨_, ρ, ackBound_4, by rw [e0], fun w a => (differentiableOnGtEval w a).differentiableWithinAt,
    (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan 0 z).1 y ?_,
    fun w a => ⟨_, ⟨mem w (hρ w a).1, (hρ w a).2⟩, rfl⟩⟩
  have L : HasDerivAt (fun t : ℂ => t • y) y 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  replace ev := (show Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) by simpa using L.continuousAt.tendsto).eventually ev
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.analyticAtGtPolynomial i j 0 z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      0 L (zero_smul _ _).symm
  have d2 := (differentiableOnGtEval 0 (Metric.mem_ball_self ackBound_4)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L (zero_smul _ _).symm
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) 0 y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (t • y)) i) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) i) 0) 0 :=
    fun i => by
      have a : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm T) :=
        (((b1Impl g r).1 T n.1).2.2.1 _).differentiableAt
      have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm T + t • Δ) Δ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm T)
      exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, zero_smul, e0]; rfl)).congr_deriv
        (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine submoduleInProof_8.imm T n.1 (Matrix.of Δ) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) c₀) 0 / co M T c₀) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t a => (mem _ a.1).1.1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c₀)).congr_of_eventuallyEq
      (ev.mono fun t a => (div_mul_cancel₀ _ a.2).symm))]
    simp only [Function.comp, zero_smul, e0, F.totalDegreeEqAeval, Pi.zero_apply]
    ring

include G l k b1Impl in
theorem aMemRange_2 (submoduleInProof_8 : MBImpl) (aevalLeMul : DifferentiableOnBallCondition_3) (commuteRefl : ValuationConditionLieCondition) : IsDomainHenselianLocalRingCondition := by
  intro g r M c 𝒯 hg 𝔥 T a
  classical
  have b := submoduleInProof_8 g r M c 𝒯 hg
  have r1 : ∀ x ∈ submoduleSubmodule 𝔥 T, finrankLeMinpoly F.AlgebraicNumbersImpl (co M x) ≤ minpolyIdentity 𝔥 T := fun x hx => by
    have hm := G.f.coeffX_7 g M 𝒯 hg.maxIdentity
    have hs := G.existsSubalgebraIsAlgebraic g M 𝒯 hg.maxIdentity hg.overSpec
    have n0 := hm.ne (rankLeMinpoly x) hx.1.2
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 n0
    have e1 := (((((G.f.binaryPolynomial _ _ _ _ _ hm).2 (hs.sub _ hs.top).2 F.AlgebraicNumbersImpl inferInstance (rankLeMinpoly x) hx.1.2).2 c₀ hc).2 _).2
      (((k.hRK _ _ F.AlgebraicNumbersImpl _ _ n0 n0).1 c₀ hc _).1 le_rfl)).trans (((G.f.submoduleMatrix_13 _ _ _ (G.f.coeffX_2 _ _ _ _ _ hm).1).2.2.2.1 _ _
        ((G.f.subIff_5 _ _ _ _ _ _ _ _ _ hm hs).2.1 F.AlgebraicNumbersImpl inferInstance (rankLeMinpoly x) hx.1.2).1).trans
          ((G.f.coeffX_9 g M 𝒯 hg.maxIdentity).2.2 (rankLeMinpoly x) hx.1.2).2.1.le)
    have e2 := (k.hRK _ _ F.AlgebraicNumbersImpl _ _ n0 (finsuppSupportedIUnionNe b hx.1)).2.1
    have e3Impl := aevalLeMul g r M c 𝒯 hg x hx.1
    have e4 := minpolyIdentityBound ((a.submoduleSubmoduleIff.1 hx).subDepLeU l) x
    have e5 := a.minpolyIdentityIdentity l (a.submoduleSubmoduleIff.1 hx)
    omega
  obtain ⟨D, Φ, Ξ, h⟩ := l.conjInProof_9 g r 𝔥 T (a.inlEqMvPolynomial l)
  obtain ⟨op, comapIffValuation, z, -, im⟩ := h.op
  have analyticAtGtPolynomial : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analyticAtGtMvPolynomial_2 (analyticAtGtMatrix b1Impl (fun i j => h.analyticAtGtPolynomial i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (elimAddCases g r M) F.AlgebraicNumbersImpl) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.conjInProof_30 _ D (Set.range fun Q w => eval (co M (Φ w)) (map F.AlgebraicNumbersImpl.subtype Q)) op
    (comapIffValuation.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact analyticAtGtPolynomial _)
  have m₀ : Φ w₀ ∈ submoduleSubmodule 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : submoduleSubmodule 𝔥 T ⊆ F.detLog (detEqUniv g r) (co M) F.AlgebraicNumbersImpl (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := specIff.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := finsuppSupportedIUnionNe b m₀.1
  refine ⟨r1, ⟨_, m₀, (r1 _ m₀).antisymm ?_, sub⟩, algebraicNumbers_5 G.f.subgroupInProof_21 (fun i => (continuousOnGt_3 b1Impl M i).mono fun _ h => h.1)
    (fun x h => finsuppSupportedIUnionNe b h.1) fun x h => a.matrixIdentity_28 (a.submoduleSubmoduleIff.1 h) ▸ commuteRefl g r M c 𝒯 hg 𝔥 x (a.submoduleSubmoduleIff.1 h),
    fun x ⟨⟨U, hU, xU⟩, sigInProof⟩ hx => ?_⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (finsuppSupportedIUnionNe b a.1)
    obtain ⟨Ψ, ρ, ackBound_4, -, d, inj, mem⟩ := existsDifferentiableOnMetric l b1Impl b (a.inlEqMvPolynomial l) hc rfl
    obtain ⟨j, hj⟩ := G.f.conjInProof_39 _ _ Ψ ρ ackBound_4 d inj
    refine ((k.hRK _ _ F.AlgebraicNumbersImpl _ _ x0 x0).1 c₀ (evalEqZero_42 (sub (yMemSubmoduleSubmodule _ a.1)) hc).1 _).2
      ⟨j, aEqZero_3.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact evalEqZero_38 (sub hy.1) hy.2 j o e
  choose cc hcc using sigInProof
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.totalDegreeEqAeval (co M) c₀ '' {y ∈ submoduleSubmodule 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ submoduleSubmodule 𝔥 T, co M y c₀ ≠ 0 → eval (F.totalDegreeEqAeval (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have isHomogeneousDvdCastRingHom : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, q1Impl, q2Impl⟩ := evalIdentity_114 P c₀
    (q2Impl x).1 (hx n Q q1Impl fun y a => (q2Impl _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using isHomogeneousDvdCastRingHom 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := evalIdentity_114 P c₀
    obtain ⟨n', Q', -, q'⟩ := evalIdentity_114 P' c₀
    refine ((G.f.conjInProof_35 _ D _ op comapIffValuation (analyticAtGtPolynomial Q).differentiableOn).2 _ (analyticAtGtPolynomial Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : elimAddCases g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.conjInProof_12 _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (minpolyIdentity 𝔥 T) A pr rfl
    (rNeAeval pr fun j => by
      by_contra! n
      have c0 : co M (Φ w₀) c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((evalEqZero_42 (sub a) b).1 e).elim))
      have := ((k.hRK _ _ F.AlgebraicNumbersImpl _ _ x0 x0).1 c₀ c0 _).2 ⟨j, aEqZero_3.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.totalDegreeEqAeval (co M) c₀ y) P).trans (evalEqZero_38 (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, subgroupInProof_7⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, s3Impl⟩ := b.proper K subgroupInProof_7 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := s3Impl p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, mvPolynomialSubring⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (arithmeticActionIdentity_2 G l (baseVarInProof_2 l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.totalDegreeEqAeval, invNeZeroDivEqInvMul_2 ⟨s, s0, mvPolynomialSubring⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun mvPolynomialSubring c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have algebraMapIdentity_3 := fun i => (continuousOnGt_3 b1Impl M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (algebraMapIdentity_3 i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (algebraMapIdentity_3 c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => finsuppSupportedIUnionNe b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := (l.conjInProof_2 g r).2.2 _ 𝔥 T (fun γ => baseVarInProof_2 l) a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, mvPolynomialSubring⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun mvPolynomialSubring c₀ ▸ q0)⟩, funext fun i => by
        rw [F.totalDegreeEqAeval, ← invNeZeroDivEqInvMul_2 ⟨s, s0, mvPolynomialSubring⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      have := existsDifferentiableOnMetric l b1Impl b ((a.submoduleSubmoduleIff.1 hy.1).inlEqMvPolynomial l) hy.2 (a.minpolyIdentityIdentity l (a.submoduleSubmoduleIff.1 hy.1))
      rwa [a.matrixIdentity_28 (a.submoduleSubmoduleIff.1 hy.1)] at this)
    _ isHomogeneousDvdCastRingHom ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]

include G l in
theorem aMembership_18 : ∃ (𝔭 : Lie (g + r)) (T : Pt (g + r)), IntegralIdentityLogCondition 𝔭 T ∧ submoduleSubmodule 𝔭 T = detEqUniv g r ∧ ∀ A, LowLieCondition A → A ∈ 𝔭 := by
  obtain ⟨𝔭, hp, h⟩ := (l.extInProof_3 g r).2.1
  obtain ⟨τ, hτ⟩ := (G.f.coefficientNormInProof_4 g).2.2.2
  have m := ((l.extInProof_8 g r).2.1 τ hτ 0 0 isSymm_zero).1
  exact ⟨𝔭, _, (h _ m).1, (h _ m).2.1, fun A => (hp A).2⟩

include G l in
theorem traceEndInlInjective (submoduleInProof_8 : MBImpl) (cl : IsDomainHenselianLocalRingCondition) : CharZeroCardCondition := by
  intro g r M c 𝒯 hg
  classical
  have b := submoduleInProof_8 g r M c 𝒯 hg
  obtain ⟨𝔭, T, a, e, -⟩ := aMembership_18 G l (g := g) (r := r)
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔭 T a
  rw [e] at d im
  refine ⟨⟨Finset.univ.filter fun V => ∀ x : elimAddCases g r M → ℂ, ∏ i ∈ V, x i ≠ 0 → subalgebraMvPolynomial 𝒯 x, fun x h => finsuppSupportedIUnionNe b h,
    fun x h => ⟨Finset.univ.filter fun i => co M x i ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y hy => ?_⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩,
    fun x _ ⟨V, h1, h2⟩ => im x ((Finset.mem_filter.1 h1).2 x h2)⟩, d⟩
  have : ∀ i, co M x i ≠ 0 → y i ≠ 0 := fun i h =>
    Finset.prod_ne_zero_iff.1 hy i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off x h
  exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun i h => this _ (Finset.prod_ne_zero_iff.1 h1 i h)⟩,
    fun o => (h2 o).imp fun _ => this _⟩

end OptimalSubvarieties.C
