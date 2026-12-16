import P.PureShimuraBounds.AlgebraicPointConditions.AlgebraicNumbersIsAlgebraicCondition
import P.PureShimuraBounds.AlgebraicPointConditions.Restrict
import P.PureShimuraBounds.AlgebraicPointConditions.InfinitePlace

set_option autoImplicit false
noncomputable section
open PureShimuraBounds.F
namespace PureShimura.TorCondition.M
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
open PureShimura.L
theorem mulIdentitySubmoduleSubmodule (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (dimInProof_3 : PureShimura.F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (alg : CharZeroFamCondition) : SubMembershipIsLeastCondition := by
  rintro D M κ _ θ 𝒯 m0 maxLeMaxRightMap b
  have mulIdentity_9 : ∀ U y, D.IntegralIdentityLogCondition U y → existsSurjectiveMapRingHom D.L D.y₀ U = D.submoduleSubmodule U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, subMembershipArithmeticAction_2 D M S ↔ ∃ U y, D.IntegralIdentityLogCondition U y ∧ S = fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← mulIdentity_9 U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [mulIdentity_9 U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (addBound_3 D ⊥ p (submoduleMemBot hp)).2.2.2.2.1
  have le : ∀ U, D.IntegralIdentityLogCondition U p → D.submoduleSubmodule (D.subDep p) p ⊆ D.submoduleSubmodule U p := fun U a v h => ⟨h.1, submoduleBound (V := D.subDep p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.IntegralIdentityLogCondition U y → p ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) → ∃ γ ∈ D.subMembership M, D.IntegralIdentityLogCondition (U.map (algebraMapIffMul γ).mulVecLin) p ∧
      arithmeticAction γ '' D.submoduleSubmodule U y = D.submoduleSubmodule (U.map (algebraMapIffMul γ).mulVecLin) p ∧ D.minpolyIdentity (U.map (algebraMapIffMul γ).mulVecLin) p = D.minpolyIdentity U y := by
    rintro U y a ⟨γ, hγ, v, hvImpl, rfl⟩
    obtain ⟨o, e⟩ := (dimInProof_3 D U y (submoduleSpanInduction a)).1 v hvImpl
    obtain ⟨c, d, f⟩ := algebraicIndependentEqZero lv mulVecLinArithmeticAction (((lv D M).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, arithmeticActionMemSubmodule (by simpa using add_mem hvImpl.2 a.2.2)⟩, by rw [← d, matrixIdentity_28 hvImpl.2], f.trans e⟩
  have zilberPinkConjectureEqToL := fun U y (a : D.IntegralIdentityLogCondition U y) => (alg D M κ θ 𝒯 m0 maxLeMaxRightMap b U y (submoduleSpanInduction a)).2
  have toSubmoduleInProof_2 : p ∈ subMembership_17 D M p := xInclusion _ _ (yMemSubmoduleSubmodule hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, toSubmoduleInProof_2⟩, fun S h => ?_⟩, zilberPinkConjectureEqToL _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, hvImpl, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c hvImpl)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (arithmeticActionIdentity _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ toSubmoduleInProof_2)
    exact ⟨_, c, f.trans ((zilberPinkConjectureEqToL U y a).symm.trans ((congrArg _ e.symm).trans (zilberPinkConjectureEqToL _ _ am))),
      mulVecLinInProof (((lv D M).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (fixedFieldMemIcc (D.subMembership M)) (((dimInProof_3 D _ p (submoduleSpanInduction am)).2.1 U (submoduleSpanInduction a) (le U a)).2 e.le)⟩
end PureShimura.TorCondition.M
namespace PureShimura.SubmoduleCondition_4.M
open Matrix Complex PureShimura.Dt Metric Filter
open MvPolynomial (eval)
open SiegelModularVarieties (MvPolynomialMetricCondition existsNeZeroInjective IdealIndRenameBindData)
variable {D : Dt} {M : ℕ} {κ : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {y : ℂ → MatrixMvPolynomialCondition D.n ℝ} [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (MatrixMvPolynomialCondition D.n ℝ)}
theorem differentiableOnGtEval (B : D.Base M θ 𝒯) (hy : D.MetricBallCondition y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.differentiableAtGtTop i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem restrictImpl_2 (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (B : D.Base M θ 𝒯) (hy : D.MetricBallCondition y) : ∃ (c₀ : κ) (r : ℂ),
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

theorem isGaloisLeFinrank (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (B : D.Base M θ 𝒯) (hy : D.MetricBallCondition y) : ∃ W, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W ∧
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

theorem dimGt_2 (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (B : D.Base M θ 𝒯) (uniformPointsIffValuationSubring : SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W)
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

theorem dimPos_2 (M0 : 0 < M) (M3Impl : 3 ∣ M) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (al : CharZeroFamCondition) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (B : D.Base M θ 𝒯) (hy : D.MetricBallCondition y)
    (uniformPointsIffValuationSubring : SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W) (IsOpenConvexCondition : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W := by
  have b0Impl : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 b0Impl
  obtain ⟨no, -⟩ := kroneckerMapEqTrace _ _ _ _ _ B.model
  have nb : D.SubSubmoduleCondition ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [xEqZero_3 (submoduleMembership e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D M κ θ 𝒯 M0 M3Impl B ⊥ (y 0) nb
  have oneMemPow : ∀ x ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule ⊥ (y 0)), ∃ γ ∈ D.subMembership M, x = arithmeticAction γ (y 0) := by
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

theorem replaceBall (addBound_3 : PureShimura.F.LieSubmoduleCondition) (dimInProof_5 : PureShimura.F.LieSubmoduleSubmoduleCondition_3) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (al : CharZeroFamCondition) (as : SequenceOfBlowupsCondition) (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2)
    (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (t0 : SubMembershipIsLeastCondition) (t1 : PureShimura.F.LieCastCondition) : ClosedCastCondition := by
  rintro D M κ _ θ 𝒯 M0 M3Impl B V U N v y w hV hy hw rk finsuppStrictBound hvImpl hU hm h
  replace t0 := t0 D M κ θ 𝒯 M0 M3Impl B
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
  obtain ⟨U', u1, primrecGtUnpair, wittVector⟩ := as D M κ θ 𝒯 M0 M3Impl B _ c₀ a1 c1
  have addBound := t1 D U U' N v y' w' a1 hw rk finsuppStrictBound hvImpl hU u1 fun t ht => ⟨primrecGtUnpair t ht, (h t ht).2⟩
  obtain ⟨W, uniformPointsIffValuationSubring, IsOpenConvexCondition, InlIdentityReprCondition⟩ := isGaloisLeFinrank k2Impl B a1
  have zMod_4 := wittVector _ _ addBound (dimGt_2 k1Impl k2Impl kroneckerMapEqTrace B uniformPointsIffValuationSubring fun t ht => ⟨IsOpenConvexCondition t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (dimInProof_5 D U' _).2 u1
  rw [sliceIdentity addBound_3 hU hm] at s2
  obtain ⟨s3Impl, s4Impl⟩ := al D M κ θ 𝒯 M0 M3Impl B _ _ (submoduleSubmoduleIdentity s1)
  obtain ⟨no, -⟩ := kroneckerMapEqTrace _ _ _ _ _ B.model
  refine ⟨W, uniformPointsIffValuationSubring, IsOpenConvexCondition 0 (mem_ball_self one_pos), InlIdentityReprCondition V hV fun t ht => (h t ht).1, dimPos_2 M0 M3Impl ch auImpl al kroneckerMapEqTrace n1 B a1 uniformPointsIffValuationSubring IsOpenConvexCondition,
    fun x hx => ?_⟩
  have submoduleInProof_20 := InlIdentityReprCondition _ s3Impl.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(primrecGtUnpair t ht).1, submoduleBound le_sup_left (primrecGtUnpair t ht).2⟩, (arithmeticActionEqEval _).symm⟩) hx
  have hValuationEqMax := (t0.2 x (wInclusion_4 uniformPointsIffValuationSubring.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, submoduleInProof_20⟩
  have mvPolynomialEval := (n1 _ _ _ no).2.2.2.1 _ _ hValuationEqMax
  have valuationMapAddEqOfLtLeftEq := (t0.2 _ hU.1).2.1
  rw [s4Impl] at mvPolynomialEval
  rw [valuationMapAddEqOfLtLeftEq]
  omega

end PureShimura.SubmoduleCondition_4.M
theorem PureShimuraBounds.F.aevalEqU {σ : ℂ ≃+* ℂ} {ζ x : ℂ} (h : σ ζ = ζ) (m : x ∈ IntermediateField.adjoin ℚ {ζ}) : σ x = x :=
  (IntermediateField.adjoin_le_iff (T := (RingHom.eqLocusField σ.toRingHom (.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
    (Set.singleton_subset_iff.2 h) m
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)
theorem replaceBase (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (k3 : SiegelModularVarieties.F.subgroupInProof_7) (lv : PureShimura.F.CanonicalHeightsImpl) (dimInProof_5 : PureShimura.F.LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) (fd : PureShimura.F.RelBoundSubmoduleSubmoduleCondition_2)
    (t0 : SubMembershipIsLeastCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (re : IntermediateFieldAdjoinCondition_11) (al : CharZeroFamCondition) (cjImpl : LieValuationPrimesCondition_2) : IntermediateFieldAdjoinCondition_6 := by
  intro S D M M0 M3Impl ζ hz
  replace cjImpl := cjImpl S D
  generalize S.C D = C at cjImpl hz ⊢
  obtain ⟨B, hζ⟩ := C.base M M0 M3Impl
  replace t0 := t0 D M _ _ _ M0 M3Impl B
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hImageMonoIdentity : ∀ U y, fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact TorCondition.aevalMemO (((lv D M).1 γ).1 a).1 b.1
  have overSpec : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ p ∈ D.X, ∃ p', SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (C.θ M) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex M σ M0 M3Impl h).1 p hp
      exact ⟨p', (C.ex M σ M0 M3Impl h).2 p p' u m c, (cjImpl σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, yMemSubmodule⟩, Set.Subset.antisymm
    (fun x h => TorCondition.xInclusion _ _ ⟨h, yMemSubmodule⟩) (hImageMonoIdentity _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (overSpec σ (aevalEqU h hz) p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D M _ _ _ M0 M3Impl B U y (submoduleSpanInduction a)).1, (k3 _ _ D.X (C.θ M)).2 SiegelModularVarieties.F.AlgebraicNumbersImpl _ {x ∈ D.submoduleSubmodule U y | D.FiniteDimensionalStarCondition x}
      (fun x h => TorCondition.xInclusion _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => isAlgebraicAlgebraMap ((auImpl _ algebraicNumbersCountable).2.1 _
        (((lieClosure D).1.image fun z => C.θ M z j / C.θ M z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := overSpec σ (s _ (algebraicNumbersIffIsAlgebraic.2 hζ)) x h.1.1
      exact ⟨x', ((lieClosure D).2.1 x' c.2.1).2 (e.trans (((lieClosure D).2.1 x h.1.1).1 h.2)),
        (mulDivMulLeftMulNeZeroIffLeftEq c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.submoduleSubmodule U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.differentiableAtGtTop i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.submoduleSubmodule U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => TorCondition.matrixIdentity_28 h.2 ▸ (lieClosure D).2.2 U x (((dimInProof_5 D U y).1 a).1 x h)
      intro p hp
      have hX := hImageMonoIdentity U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (SubmoduleCondition_4.ackMembershipMembership (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D M M0
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D M).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction u (submoduleSpanInduction a)
    refine ⟨_, Set.mem_biUnion hP ⟨TorCondition.mulVecLinInProof u d, _, r, n⟩, ?_⟩
    rw [TorCondition.matrixIdentity_28 (x := arithmeticAction γ y) (y := 0) (by rw [sub_zero]; exact TorCondition.arithmeticActionMemSubmodule a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (TorCondition.arithmeticActionIdentity _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right]⟩
end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
