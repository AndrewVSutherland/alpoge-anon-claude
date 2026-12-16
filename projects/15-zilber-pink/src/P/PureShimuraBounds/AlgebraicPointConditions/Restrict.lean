import P.MixedShimuraVarieties.MixedLieSubalgebras.Chart

set_option autoImplicit false
noncomputable section
namespace PureShimura.SubmoduleCondition_4
open Matrix Complex PureShimura.Dt Metric Filter
open MvPolynomial (eval)
open SiegelModularVarieties (MvPolynomialMetricCondition existsNeZeroInjective IdealIndRenameBindData)

variable {D : Dt} {κ : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {y : ℂ → MatrixMvPolynomialCondition D.n ℝ}

theorem notBallCountable (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (h : D.MetricBallCondition y) {r : ℝ} (tendstoGtAtTop : 0 < r) (r1 : r ≤ 1) : ¬ (y '' ball 0 r).Countable := by
  intro c
  obtain ⟨h1, h2, t, ht, h3⟩ := h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.co D.y₀ (y t) = D.co D.y₀ (y 0) := funext fun i =>
    ((h1 i).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) (mem_of_superset (ball_mem_nhds 0 tendstoGtAtTop) fun s hs =>
        (c.image fun x => D.co D.y₀ x i).isTotallyDisconnected _ (Set.image_image _ _ _).ge
          ((convex_ball 0 r).isPreconnected.image _ ((h1 i).continuousOn.mono (ball_subset_ball r1))) ⟨s, hs, rfl⟩
            ⟨0, mem_ball_self tendstoGtAtTop, rfl⟩) ht
  obtain ⟨-, a, b⟩ := chartImpl ch auImpl x0 (h2 0 (mem_ball_self one_pos))
  exact h3 ((((auImpl D).2.2 _ x0).2.2.2 _ _ a b).1 _ (e ▸ (chartImpl ch auImpl x0 (h2 t ht)).2.2))

theorem ackMembershipMembership {V : Set (MatrixMvPolynomialCondition D.n ℝ)} (h : SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) V) {p q : MatrixMvPolynomialCondition D.n ℝ} (hp : p ∈ V) (hq : q ∈ D.X)
    (e : IdealIndRenameBindData (θ p) (θ q)) : q ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := e
  refine ⟨hq, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := t hf
  have : eval (s • θ p) P = s ^ k * eval (θ p) P := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  exact (congrArg (eval · P) e).trans (this.trans (mul_eq_zero_of_right _ (hp.2 _ hf)))

theorem invNeZeroSmulSmul {a b : κ → ℂ} (h : IdealIndRenameBindData a b) : IdealIndRenameBindData b a :=
  h.elim fun s u => ⟨s⁻¹, inv_ne_zero u.1, by rw [u.2, inv_smul_smul₀ u.1]⟩
theorem arithmeticActionEqEval {n : ℕ} (x : MatrixMvPolynomialCondition n ℝ) : arithmeticAction 1 x = x := by simp [arithmeticAction]
theorem wInclusion_4 {V : Set (MatrixMvPolynomialCondition D.n ℝ)} (h : SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) V) : V ⊆ D.X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ u => u.1

section
variable [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (MatrixMvPolynomialCondition D.n ℝ)}

theorem differentiableOnGtEval (B : D.Base 3 θ 𝒯) (hy : D.MetricBallCondition y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.differentiableAtGtTop i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem restrictImpl_2 (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (B : D.Base 3 θ 𝒯) (hy : D.MetricBallCondition y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.MetricBallCondition fun t => y (r * t) := by
  have b0Impl : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 b0Impl))
  obtain ⟨r, tendstoGtAtTop, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := differentiableOnGtEval B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds b0Impl)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 tendstoGtAtTop.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg tendstoGtAtTop.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have notBallCountable := notBallCountable ch auImpl hy tendstoGtAtTop r1
  rw [← im, Set.image_image] at notBallCountable
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      notBallCountable ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem isGaloisLeFinrank (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (B : D.Base 3 θ 𝒯) (hy : D.MetricBallCondition y) : ∃ W, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := differentiableOnGtEval B hy
  have mLeN : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have uniformPointsIffValuationSubring := (k2Impl _ _ _ _ _ B.model).1 _ mLeN ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, uniformPointsIffValuationSubring, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem dimGt_2 (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (B : D.Base 3 θ 𝒯) (uniformPointsIffValuationSubring : SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    MvPolynomialMetricCondition (SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W) fun t => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have zilberPinkConjectureEqToL := (kroneckerMapEqTrace _ _ _ _ _ B.model).2 W c₀ uniformPointsIffValuationSubring h0
  have pr := (((k2Impl _ _ _ _ _ B.model).2 c₀).1 W uniformPointsIffValuationSubring h0).1
  generalize SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W = d at j zilberPinkConjectureEqToL
  by_contra e
  have : d + 1 ≤ SiegelModularVarieties.F.mulEqSum (SiegelModularVarieties.F.existsDifferentiableOnMetric θ c₀ W) := by
    refine ((k1Impl _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem xEqZero_3 {n : ℕ} {x : MatrixMvPolynomialCondition n ℝ} (a : x ∈ submoduleInProof_2 (⊥ : CoeffConstantZeroCondition n)) : x = 0 :=
  (Submodule.span_le (p := ⊥)).2 (Set.forall_mem_image.2 (by
    rintro _ rfl; exact funext fun _ => Rat.cast_zero)) a

theorem dimPos_2 (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (al : CharZeroFamCondition) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (B : D.Base 3 θ 𝒯) (hy : D.MetricBallCondition y)
    (uniformPointsIffValuationSubring : SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W) (IsOpenConvexCondition : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W := by
  have b0Impl : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 b0Impl
  obtain ⟨no, -⟩ := kroneckerMapEqTrace _ _ _ _ _ B.model
  have nb : D.SubSubmoduleCondition ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [xEqZero_3 (submoduleMembership e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D 3 κ θ 𝒯 three_pos dvd_rfl B ⊥ (y 0) nb
  have oneMemPow : ∀ x ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule ⊥ (y 0)), ∃ γ ∈ D.subMembership 3, x = arithmeticAction γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (arithmeticAction γ) (sub_eq_zero.1 (xEqZero_3 b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W uniformPointsIffValuationSubring
    ⟨fun x a => ackMembershipMembership uniformPointsIffValuationSubring.1 (IsOpenConvexCondition 0 b0Impl) (wInclusion_4 o.1 a) ((B.sep _ x0 _ (wInclusion_4 o.1 a)).2 (oneMemPow x a)),
      fun a => notBallCountable ch auImpl hy one_pos le_rfl ?_⟩)
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : FlipCondition D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := oneMemPow _ (a (IsOpenConvexCondition t ht))
  exact ⟨γ.1, c.symm⟩
end

theorem sliceIdentity (addBound_3 : F.LieSubmoduleCondition) {U : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ} (hU : D.IntegralIdentityLogCondition U x) (hm : D.minpolyIdentity U x = D.sd x) :
    D.slice (D.subDep x) x = D.slice U x := by
  have a := addBound_3 D _ _ (submoduleSubmoduleIdentity hU)
  have b := (addBound_3 D _ _ (submoduleSubmoduleIdentity a.2.2.2.2.1)).2.2.2.2.2.2.1
  have c : D.subDep x ≤ U := sInf_le (s := {U | D.Sub U ∧ x ∈ submoduleInProof_2 U}) hU.2
  have d : D.slice (D.subDep x) x ≤ D.slice U x := inf_le_inf_right _ (Submodule.span_mono (Set.image_mono c))
  exact Submodule.eq_of_le_of_finrank_eq d (b.trans (hm.symm.trans a.2.2.2.2.2.2.1.symm))

theorem spanIff (addBound_3 : F.LieSubmoduleCondition) (dimInProof_5 : F.LieSubmoduleSubmoduleCondition_3) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (al : CharZeroFamCondition) (as : SequenceOfBlowupsCondition) (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2)
    (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (t0 : F.LieArithmeticActionCondition) (t1 : F.LieCastCondition) : F.T2Impl := by
  rintro D _ κ _ θ 𝒯 M0 M3Impl B rfl V U N v y w hV hy hw rk finsuppStrictBound hvImpl hU hm h
  replace t0 := t0 D 3 κ θ 𝒯 M0 M3Impl B rfl
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, finsuppStrictBound, h⟩ : ∃ (c₀ : κ) (y' : ℂ → MatrixMvPolynomialCondition D.n ℝ) (w' : ℂ → FlipCondition D.n ℂ), y 0 = y' 0 ∧
      D.MetricBallCondition y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective w') ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.DifferentiableOnIccCondition (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := restrictImpl_2 ch auImpl B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans finsuppStrictBound, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, primrecGtUnpair, wittVector⟩ := as D 3 κ θ 𝒯 M0 M3Impl B _ c₀ a1 c1
  have addBound := t1 D U U' N v y' w' a1 hw rk finsuppStrictBound hvImpl hU u1 fun t ht => ⟨primrecGtUnpair t ht, (h t ht).2⟩
  obtain ⟨W, uniformPointsIffValuationSubring, IsOpenConvexCondition, InlIdentityReprCondition⟩ := isGaloisLeFinrank k2Impl B a1
  have zMod_4 := wittVector _ _ addBound (dimGt_2 k1Impl k2Impl kroneckerMapEqTrace B uniformPointsIffValuationSubring fun t ht => ⟨IsOpenConvexCondition t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (dimInProof_5 D U' _).2 u1
  rw [sliceIdentity addBound_3 hU hm] at s2
  obtain ⟨s3Impl, s4Impl⟩ := al D 3 κ θ 𝒯 M0 M3Impl B _ _ (submoduleSubmoduleIdentity s1)
  obtain ⟨no, -⟩ := kroneckerMapEqTrace _ _ _ _ _ B.model
  refine ⟨W, uniformPointsIffValuationSubring, IsOpenConvexCondition 0 (mem_ball_self one_pos), InlIdentityReprCondition V hV fun t ht => (h t ht).1, dimPos_2 ch auImpl al kroneckerMapEqTrace n1 B a1 uniformPointsIffValuationSubring IsOpenConvexCondition,
    fun x hx => ?_⟩
  have submoduleInProof_20 := InlIdentityReprCondition _ s3Impl.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(primrecGtUnpair t ht).1, submoduleBound le_sup_left (primrecGtUnpair t ht).2⟩, (arithmeticActionEqEval _).symm⟩) hx
  have hValuationEqMax := (t0.2 x (wInclusion_4 uniformPointsIffValuationSubring.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, submoduleInProof_20⟩
  have mvPolynomialEval := (n1 _ _ _ no).2.2.2.1 _ _ hValuationEqMax
  have valuationMapAddEqOfLtLeftEq := (t0.2 _ hU.1).2.1
  rw [s4Impl] at mvPolynomialEval
  rw [valuationMapAddEqOfLtLeftEq]
  omega

theorem replaceThreePos (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_5 : F.LieSubmoduleSubmoduleCondition_3) (al : CharZeroFamCondition) (re : SubmoduleIsHomogeneousCondition) (siImpl : AnalyticAtFderivCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (co : IsAlgClosedIdealCondition)
    (t0 : F.LieArithmeticActionCondition) (t2 : F.T2Impl) : NumberFieldSubmoduleCondition := by
  intro D κ _ θ 𝒯 B V hV ε e0
  classical
  replace t0 := t0 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, IdealIndRenameBindData (θ p) (θ q) → D.lieMvPolynomial q ⊆ D.lieMvPolynomial p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, ackMembershipMembership (d ▸ (al D 3 κ θ 𝒯 three_pos dvd_rfl B U x (submoduleSubmoduleIdentity c)).1.1) w b e⟩
  obtain ⟨c, PP, c0, re⟩ := re D
  choose 𝒞 s1 s2 using fun P => siImpl D P c c0
  choose L leCiSupBddAboveRangeLe using fun P => leCiSupBddAboveRangeLe D P c c0
  choose C co using fun a => co D 3 κ θ 𝒯 three_pos dvd_rfl B a V (ε / 2) hV (half_pos e0)
  obtain ⟨K, K1, K2⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ P ∈ PP, L P ≤ K := (PP.finite_toSet.image L).bddAbove.elim fun K h =>
    ⟨max 1 K, le_max_left _ _, fun P u => le_max_of_le_right (h ⟨P, u, rfl⟩)⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset D.IsCompactIndLinearIndependentYData, ∀ P ∈ PP, ∀ a ∈ 𝒞 P, a ∈ A := ⟨PP.biUnion fun P => (s1 P).toFinset,
    fun P u a w => Finset.mem_biUnion.2 ⟨P, u, (s1 P).mem_toFinset.2 w⟩⟩
  refine ⟨(∑ a ∈ A, C a) * K ^ (ε / 2), fun r T S T1 hS hp hc => ?_⟩
  have T2Impl : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  choose! q q1Impl q2Impl q3Impl using fun p (u : p ∈ S) => show ∃ q, IdealIndRenameBindData (θ p) (θ q) ∧ D.lieMvPolynomial q = D.lieMvPolynomial p ∧
      ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P c q by
    have a := wInclusion_4 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (invNeZeroSmulSmul f)), P, d, e⟩
  choose! v hvImpl using fun x (u : x ∈ S.image q) => show ∃ v : FlipCondition D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ a ∈ A, x ∈ a.set) ∧
      (∀ i j, |(v i j : ℝ)| ≤ K * T ^ 2) ∧ ∃ U N, D.IntegralIdentityLogCondition U x ∧ D.minpolyIdentity U x = D.sd x ∧ D.AddSubmonoidFormIsHomogeneousData U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, a4Impl⟩ := hS p u
    obtain ⟨P, b1Impl, b2Impl⟩ := q3Impl p u
    rw [← q2Impl p u] at a2 a4Impl
    obtain ⟨U, c1, c2, c3Impl⟩ := ((t0.2 _ b2Impl.1).2.2 N).1 a4Impl
    obtain ⟨v, d1, d2⟩ := leCiSupBddAboveRangeLe P U _ N b2Impl (submoduleSubmoduleIdentity c1) c3Impl
    exact ⟨v, ⟨ackMembershipMembership hV a1 b2Impl.1 (q1Impl p u), (t0.2 _ b2Impl.1).2.1.symm.trans a2, (s2 P _ b2Impl).imp fun a w =>
      ⟨hA P b1Impl a w.1, w.2⟩⟩, fun i j => (d1 i j).trans (by have := K2 P b1Impl; gcongr), U, N, c1, c2, c3Impl.1, d2⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt (s := A) (f := fun a => C a * (K * T ^ 2) ^ (ε / 2))
    (g := fun a => (((S.image q).filter (· ∈ a.set)).card : ℝ)) (by
      rw [← Finset.sum_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← mul_assoc, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      refine hc.trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := q1Impl p u
        obtain ⟨s', a', b'⟩ := invNeZeroSmulSmul (q1Impl p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((hvImpl x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', x2Impl, y, w, y1Impl, y2, rfl, hRLeY, maxInProof, ofRealInv⟩ := co a _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, a4Impl⟩ := hvImpl x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((addBound_3 D U x (submoduleSubmoduleIdentity a3)).2.2.2.2.2.2.2.2 N _ a4Impl x a3.1).2 (submoduleSubmoduleIdentity a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, a4Impl, ackBound_2⟩ := hvImpl x' (Finset.mem_filter.1 x2Impl).1
  have b0Impl : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have b1Impl := submoduleSubmoduleIff addBound_3 dimInProof_3 a3 (((addBound_3 D U _ (submoduleSubmoduleIdentity a3)).2.2.2.2.2.2.2.2 N _ ackBound_2 _ (y1Impl.2.1 0 b0Impl)).1 (hRLeY ▸ (ofRealInv 0 b0Impl).2))
  obtain ⟨W, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := t2 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl V U N _ y w hV y1Impl y2 maxInProof hRLeY ackBound_2 (((dimInProof_5 D U _).1 a3).1 _ b1Impl)
    (((dimInProof_3 D U _ (submoduleSubmoduleIdentity a3)).1 _ b1Impl).2.trans (a4Impl.trans (a1.2.1.trans (hvImpl _ x1).1.2.1.symm))) ofRealInv
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at j2Impl hValuationSubringGtPowerSeries
  exact ⟨p, u, W, j1Impl, ackMembershipMembership j1Impl.1 j2Impl (wInclusion_4 hV (hS p u).1) (invNeZeroSmulSmul (q1Impl p u)), q2Impl p u ▸ hValuationSubringGtPowerSeries⟩

end PureShimura.SubmoduleCondition_4
