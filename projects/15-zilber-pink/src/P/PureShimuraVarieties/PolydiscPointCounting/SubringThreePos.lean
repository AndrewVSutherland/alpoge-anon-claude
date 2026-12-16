import P.MixedShimuraVarieties.MixedLieSubalgebras.InfDistCondition
import P.PureShimuraVarieties.PolydiscPointCounting.Chart
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.PureShimuraVarieties.PolydiscPointCounting.BaseRedIdx
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Count
import P.MixedShimuraVarieties.MixedLieSubalgebras.SubgroupMembership

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial Filter Topology PureShimuraBounds PureShimuraBounds.PolydiscPointCounting
open SiegelModularVarieties (Pt)
open SiegelModularVarieties.SequenceOfBlowupsCondition (sym isTranscendenceBasisEqTrdeg matrixInProof_34 symIdentity_2 analyticAtGtSym vEqW symIdentity_13)
open SiegelOptimalBounds.DeprecatedContDiffTheory (addMem addMemNegMem addGtMul submoduleExt_3)
open MixedSiegelBounds.C.BinaryPolynomialTopCondition (countImpl analyticAtGtSym_2 analyticAtGtSym_5 nMembership_4)
open PureShimura.N.EventuallyNhdsIffBallGermTheory (existsBall differentiableAtGtTop)
variable {g r M n Z b : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝔉 : MatrixMvPolynomialCondition B.D.n ℝ → Prop}

theorem logPosMulLeMulOfNonnegRightGt : submoduleResidueField fun 𝔉 c => submoduleValuationSubring_2 r M B θ 𝔉 n c where
  un ι _ 𝔉 c k h hk e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := by
    obtain ⟨i, T', u, w, x⟩ := OptimalSubvarieties.N.logPos_2 (fun _ : ι => (c : ℝ)) (fun i p => 𝔉 i p.2) (fun p m => (hT p m).2.1)
      ((mul_le_mul_of_nonneg_right (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right c hk)
        (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)
    obtain ⟨p, m, p', m', k⟩ := h i e ι' L β Y T' v f Q e0 e1 c1 y hf hQ (fun p m => ⟨(hT p (u m)).1, w p m, (hT p (u m)).2.2⟩) x
    exact ⟨p, u m, p', u m', k⟩
  up _ _ _ _ h u l e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := h e ι' L β Y T v f Q e0 e1 c1 y hf hQ
    (fun p m => ⟨(hT p m).1, u _ (hT p m).2.1, (hT p m).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)

theorem powIdentity_790 [Fintype κ] (padicIntDistinct : ModularOptimalSubvarieties.SubmoduleCardCondition_6) (coe : MixedSiegelBounds.C.TailGtPolynomialCondition) (expSymExp : MixedSiegelBounds.C.SubmoduleExpSymCondition) (hValuationSubringGtPowerSeries : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealCondition) (schemeSettingSubgroup : ValuationConditionSubmoduleCondition_2) (valuationLtOne : SiegelOptimalBounds.ValuationCondition (g + 1) M b)
    (h1 : b ≤ Z) (h2 : g + r ≤ Z) (h3 : n ≤ Z) (BoundedDegreeCondition_3 : ContainsSpecialLinearImpl Z) (ce : subalgebraMatrix B.D θ Z 𝔉) : submoduleValuationSubring_2 r M B θ 𝔉 n (A 22 Z) := by
  classical
  intro e ι MulNeZeroMapMulCondition β _ Y S v f Q he en hContDiffEqContDiffFst hY hf hQ hS hc
  have casesOnInProof_4 := SiegelOptimalBounds.BallEvalCondition_2.idealIffMono
  obtain ⟨a, posOfNeZero, w, u, w1Impl, w2Impl, submoduleExpSym⟩ := ce
  obtain ⟨I, _, _, L₀, τ, z, s, c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound⟩ := schemeSettingSubgroup g r a M b (A 1 Z) valuationLtOne (ValInvImpTheory.powIdentity_2 h1) (ValInvImpTheory.ad (j := 0) BoundedDegreeCondition_3 h2 posOfNeZero)
  rw [ValInvImpTheory.addIdentity_4] at c1 c2 c3Impl dvdRflMk htFinrankBound
  obtain ⟨L, l1, l2Impl, expLeNorm, logLeMul, addBound_3⟩ := submoduleExpSym I L₀ z _ _ (ValInvImpTheory.powIdentity_2 le_rfl) c3Impl c2
  rw [ValInvImpTheory.addIdentity_4] at l2Impl expLeNorm logLeMul addBound_3
  have b0Impl : A (9 + 1) Z ≤ A 16 Z := ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)
  have b1Impl : 16 ≤ A 16 Z := ValInvImpTheory.coeffEqSupport BoundedDegreeCondition_3 (by decide)
  have b2Impl : 2 * (n * (A 16 Z + A 16 Z)) ≤ A 19 Z := ValInvImpTheory.evalGtIdentity BoundedDegreeCondition_3 (ValInvImpTheory.coeffEqSupport BoundedDegreeCondition_3 (by decide)) (ValInvImpTheory.evalGtIdentity BoundedDegreeCondition_3 (ValInvImpTheory.powIdentity_2 h3) (ValInvImpTheory.ad BoundedDegreeCondition_3 le_rfl le_rfl))
  have b3Impl : n + A 16 Z ≤ A 19 Z := ValInvImpTheory.ad BoundedDegreeCondition_3 (ValInvImpTheory.powIdentity_2 h3) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))
  have b4Impl : MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Fintype.card ι + (20 + 7) + 11) (A 19 Z) ≤ A 22 Z := by
    rw [← SiegelOptimalBounds.tailIdentity, ValInvImpTheory.addEqAck (j := 21)]
    exact (MixedShimuraBounds.ackBound_15 _ _).trans (ack_le_ack (by decide) (ValInvImpTheory.ad BoundedDegreeCondition_3 (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))
      (le_trans (by omega) (ValInvImpTheory.ad BoundedDegreeCondition_3 (ValInvImpTheory.powIdentity_2 h3) (ValInvImpTheory.coeffEqSupport BoundedDegreeCondition_3 (show 38 ≤ _ by decide))))))
  obtain ⟨K, hK⟩ := SiegelOptimalBounds.BallEvalCondition_2.cardEquiv I L _ _ b1Impl (by decide) l2Impl expLeNorm
  obtain ⟨F, f1, f2⟩ := SiegelOptimalBounds.C.mvPolynomialEqZero_16 (Set.range f)
  obtain ⟨F', q1Impl, q2Impl⟩ := SiegelOptimalBounds.C.mvPolynomialEqZero_16 (Set.range Q)
  have subIsSymm : ∀ t, sym (isTranscendenceBasisEqTrdeg (τ t)) = τ t := fun t => symIdentity_2 (ofNatCond_2 t).1.1
  choose k k3 k4 using fun n' : F => show ∃ k ≤ n, n'.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n'.2
    exact hj ▸ (hf j).1
  have toSubmoduleInProof_2 : ∀ x ∈ submoduleInProof_39 a, ∀ T (P : F), eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ ((T, w x) : B.P r)) P.1 = 0 ↔
      eval (fun i => OptimalSubvarieties.co M T i.1 * u x i.2) P.1 = 0 := fun x m T P => by
    obtain ⟨c, c0, q⟩ := (w2Impl x m).2.2.2.1
    rw [show intermediateFieldIdentity (OptimalSubvarieties.co M) θ ((T, w x) : B.P r) = fun i => c * (OptimalSubvarieties.co M T i.1 * u x i.2) from funext fun i => by
      rw [intermediateFieldIdentity, q]; exact mul_left_comm _ _ _, SiegelOptimalBounds.C.mvPolynomialIdentity_2 (k4 P), mul_eq_zero_iff_left (pow_ne_zero _ c0)]
  choose! tt ht using fun p hp => show ∃ t, ((τ t, w (z t)) : B.P r) = p from
    let ⟨x, m, q⟩ := w1Impl _ (hS p hp).2.1
    let ⟨t, t1, t2⟩ := dvdRflAlg _ (hS p hp).1 x m
    ⟨t, Prod.ext t1 ((congrArg w t2).trans q)⟩
  have a1 : ∀ ξ, AnalyticAt ℂ (fun ξ : matrixInProof_34 (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inl) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a2 : ∀ ξ, AnalyticAt ℂ (fun ξ : matrixInProof_34 (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inr) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a3 : ∀ ξ : matrixInProof_34 (g + r) ⊕ Fin a → ℂ, ξ ∘ Sum.inr ∈ submoduleInProof_39 a → AnalyticAt ℂ
      (fun ξ : matrixInProof_34 (g + r) ⊕ Fin a → ℂ => contDiffAtEqFderiv ((sym (ξ ∘ .inl), w (ξ ∘ .inr)) : B.P r)) ξ := fun ξ m => analyticAt_pi_iff.2 (by
    rintro (i | i)
    exacts [analyticAtGtSym (a1 ξ) _ _, ((w2Impl _ m).2.1 i).comp_of_eq (a2 ξ) rfl])
  obtain ⟨_, m1, _, prodEqMul, d, ζ, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem⟩ := countImpl (N := F ⊕ F') (B := matrixInProof_34 (g + r) ⊕ Fin a)
    (ψ := Sum.elim (fun P p => eval (fun i => OptimalSubvarieties.co M (sym (p.2 ∘ .inl)) i.1 * u (p.2 ∘ .inr) i.2) P.1)
      fun P p => eval (Sum.elim p.1 (contDiffAtEqFderiv ((sym (p.2 ∘ .inl), w (p.2 ∘ .inr)) : B.P r))) P.1)
    SiegelOptimalBounds.C.unfoldENNRealTendstoHcont MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight casesOnInProof_4 padicIntDistinct K (L := L) (y := fun t => Sum.elim (isTranscendenceBasisEqTrdeg (τ t)) (z t)) (continuous_pi (by
      rintro (i | i)
      exacts [((submoduleExt_3 casesOnInProof_4 (dvdRflMk _ _) c3Impl.mvPolynomialMemP).1 0).continuous, (continuous_apply i).comp c3Impl.analyticAtGtPolynomial.continuous]))
    (fun t t' h => ofNatCond (Prod.ext ((subIsSymm t).symm.trans ((congrArg sym (funext fun i => congrFun h (.inl i))).trans (subIsSymm t')))
      (funext fun i => congrFun h (.inr i)))) (by
      rintro (P | P) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          ((analyticAtGtSym_2 coe expSymExp M ((subIsSymm t).symm ▸ (ofNatCond_2 t).1) i.1).comp_of_eq ((a1 _).comp analyticAt_snd) rfl).mul
            (((w2Impl _ (c3Impl.powBoundCastInjective t)).2.2.1 i.2).comp_of_eq ((a2 _).comp analyticAt_snd) rfl))
      · refine (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analyticAt_pi_iff.1
          ((a3 (Sum.elim (isTranscendenceBasisEqTrdeg (τ t)) (z t)) (c3Impl.powBoundCastInjective t)).comp_of_eq analyticAt_snd rfl) i])
    (Sum.elim (fun i t => s t * OptimalSubvarieties.co M (τ t) i.1 * u (z t) i.2) fun i t => contDiffAtEqFderiv ((τ t, w (z t)) : B.P r) i)
    (Sum.elim (fun P => rename (.inr ∘ .inl) P.1) fun P => rename (Sum.map id .inr) P.1) (D := A 16 Z + A 16 Z) (by
      rintro (i | i | i)
      exacts [addGtMul (addMem (addMemNegMem l1 (htFinrankBound i.1)) b0Impl) (logLeMul i.2), addMem (addMemNegMem l1 (dvdRflMk i.1 i.2)) (by omega), addMem (addBound_3 i) le_self_add]) (by
      rintro (P | P) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (k4 P).totalDegree_le.trans (k3 P)
      · obtain ⟨j, hj⟩ := q1Impl P.2
        exact hj ▸ hQ j) (by
      rintro (P | P) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, subIsSymm]
      · exact (congrArg (eval · P.1 = 0) (funext fun i => mul_assoc _ _ _)).to_iff.trans
          ((congrArg (· = 0) (SiegelOptimalBounds.C.mvPolynomialIdentity_2 (k4 P) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (ofNatCond_2 t).2)))
      · exact (congrArg (eval · P.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (by omega) b2Impl (hK _ .inr _ (le_of_add_le_right b3Impl) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t, w (z t))) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (P | P) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, subIsSymm]
      · obtain ⟨j, hj⟩ := f1 P.2
        rw [← toSubmoduleInProof_2 _ (c3Impl.powBoundCastInjective _), ht p hp]
        exact hj ▸ (hS p hp).2.2.1 j
      · obtain ⟨j, hj⟩ := q1Impl P.2
        rw [ht p hp]
        exact hj ▸ (hS p hp).2.2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans
        ((congrArg (fun t => ((τ t, w (z t)) : B.P r)) h).trans (ht q hq))]
      exact (mul_le_mul (Nat.cast_le.2 b4Impl) (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le (Nat.cast_pos.2 he)
        (Nat.cast_le.2 (by omega)))) (Real.rpow_nonneg (zero_le_one.trans hY) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 m1) (Finset.mem_image.1 prodEqMul)
  choose H H0 hH using impLieMem
  have z0 : ζ 0 ∘ .inr ∈ submoduleInProof_39 a := continuousLinearMapInProof ▸ c3Impl.powBoundCastInjective _
  have s0 : sym (ζ 0 ∘ .inl) = τ (tt p) := continuousLinearMapInProof ▸ subIsSymm _
  have op : IsOpen (submoduleInProof_39 a) := by
    rw [submoduleInProof_39, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨ρ, r1, r2⟩ := existsBall ((((a3 _ z0).comp g2).eventually_analyticAt.and g1.eventually_analyticAt).and
    (((((a2 _).comp g2).continuousAt.eventually ((op.eventually_mem z0).and (eventually_nhdsWithin_iff.1 (w2Impl _ z0).2.2.2.2))).and
      (((analyticAtGtSym_5 _).comp ((a1 _).comp g2)).continuousAt.eventually_mem ((hValuationSubringGtPowerSeries g).1.mem_nhds ((nMembership_4 (symIdentity_13 _)).2
        (Set.mem_of_eq_of_mem s0 (ofNatCond_2 _).1))))).and (liftExistsNatGe.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))
  have o := differentiableAtGtTop fun t ht => (r1 t ht).1.1
  rw [← continuousLinearMapInProof] at decayLog
  refine ⟨p, hp, p', hp', fun t => (sym (ζ (ρ * t) ∘ .inl), w (ζ (ρ * t) ∘ .inr)), fun t => d (ρ * t),
    ⟨⟨fun i => o (.inl i), fun t ht => (nMembership_4 (symIdentity_13 _)).1 (r1 t ht).2.1.2⟩, fun i => o (.inr i),
      fun t ht => (w2Impl _ (r1 t ht).2.1.1.1).1, by_contra fun q => decayLog (r2 (fun s => ζ s = ζ 0) fun t ht => ?_)⟩,
    differentiableAtGtTop (f := d) fun t ht => (r1 t ht).1.2, ?_, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht =>
      ⟨fun k => f2 _ (fun P => (toSubmoduleInProof_2 _ (r1 t ht).2.1.1.1 _ P).2 ((r1 t ht).2.2.1 (.inl P))) _ ⟨k, rfl⟩,
        fun l => q2Impl _ (fun P => (r1 t ht).2.2.1 (.inr P)) _ ⟨l, rfl⟩⟩⟩
  · have := of_not_not fun m => q ⟨t, ht, m⟩
    simp only [mul_zero, Prod.mk.injEq] at this
    exact funext (Sum.rec (congrFun (vEqW this.1)) (congrFun (of_not_not fun m => (r1 t ht).2.1.1.2 m this.2)))
  · show ((sym (ζ (ρ * 0) ∘ .inl), w (ζ (ρ * 0) ∘ .inr)) : B.P r) = p
    rw [mul_zero, s0, continuousLinearMapInProof]
    exact ht p hp
  · show d (ρ * 0) = _
    rw [mul_zero, subgroupInProof_2, ht p' hp']
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem subringThreePos (H : mvPolynomialInProof_1028.filterInProof_5) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (ce : ContainsSpecialLinearUnivCondition) (subInProof_6 : ForAllDataMatrixCondition_2) (li : ContainsSpecialLinearCondition_7) (logHeightBound : IsAlgClosedMvPolynomialCondition) (natDegreeEqQ : SubringMatrixCondition_3) (un : MatrixAnalyticOnNhdCondition) (no : MvPolynomialMonicCondition_2) (rangeLeStar : PolydiscPointCounting.NumberFieldSubmoduleCondition)
    (sg : LinearMapRangeCondition) (ac : AppendBijTheory.SubalgebraContainsSpecialLinear) (padicIntDistinct : ModularOptimalSubvarieties.SubmoduleCardCondition_6) (coe : MixedSiegelBounds.C.TailGtPolynomialCondition) (expSymExp : MixedSiegelBounds.C.SubmoduleExpSymCondition) (hValuationSubringGtPowerSeries : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealCondition)
    (valuationLtOne : ∀ g M, MixedSiegelBounds.subringInProof 5 g M → SiegelOptimalBounds.ValuationCondition g M (SiegelOptimalBounds.E 20 M)) (F S) : SubmoduleCompletionCondition_12 F S := fun schemeSettingSubgroup G ge withLpEqStar g M lv r B R finiteTypeEqSpec sd => by
  have l : subringInProof M R := ⟨lv.1, lv.aDvdM three_pos (le_trans (by omega) (SiegelOptimalBounds.rBound 6 _)), (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1⟩
  obtain ⟨K, ζ, z, b₀, b0Impl, i⟩ := withLpEqStar B.D M R sd l
  have u := J.idLeG G.tosubmoduleCompletion
  have B1Impl : ContainsSpecialLinearImpl (F R) := sd.1.trans (u R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe h).trans (G.le x)
  have valueEqZero_24 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (G.pairIdentity x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have b1Impl : F R ≤ b := hb ▸ ValInvImpTheory.powIdentity_2 le_rfl
  have b2Impl : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have BijectiveFderivCondition : R ≤ F^[5] R := MixedShimuraBounds.powBoundInProof_28 G.tosubmoduleCompletion (m := 0) (by decide) R
  have SubmonoidCondition_8 : ContainsSpecialLinearImpl (F^[5] R) := sd.1.trans BijectiveFderivCondition
  have := valuationIdentity_6 H ho subInProof_6 natDegreeEqQ un no rangeLeStar logHeightBound l.1 l.2.1 ((S.C B.D).base M l.1 l.2.1).1
    (li 1 ![ζ] _ B1Impl (le_trans (by decide) B1Impl) fun i => by rwa [Subsingleton.elim i 0]) (ge B.D R b sd b1Impl).1 ce sg
    (ac B.D _ K M 1 _ _ b i (hb ▸ AppendBijTheory.monotoneInProof_9 3 b0Impl)) (logPosMulLeMulOfNonnegRightGt (r := r) (M := M) (n := R)) (Z := F^[5] R)
    ((AppendBijTheory.addLeAck_3 (B1Impl.trans b1Impl) b1Impl).trans ((valueEqZero_24 _).trans (G.mono ((valueEqZero_24 _).trans (G.mono ((fa _ (by decide)).trans (G.mono b2Impl)))))))
    fun _ => powIdentity_790 padicIntDistinct coe expSymExp hValuationSubringGtPowerSeries schemeSettingSubgroup (valuationLtOne _ M lv.succImpl) (((SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) M).trans finiteTypeEqSpec.1).trans BijectiveFderivCondition) (finiteTypeEqSpec.2.trans BijectiveFderivCondition) BijectiveFderivCondition SubmonoidCondition_8
  refine logPosMulLeMulOfNonnegRightGt.up _ _ _ _ this (fun y ⟨P, p1, p2⟩ => ⟨P, AppendBijTheory.castLeSubgroup p1 ((u R).trans b1Impl), AppendBijTheory.impSubmodule p2 (one_div_le_one_div_of_le
    (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) sd.1)) (Nat.cast_le.2 ((u R).trans b1Impl)))⟩) ?_
  exact (ValInvImpTheory.evalGtIdentity SubmonoidCondition_8 (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.evalGtIdentity SubmonoidCondition_8 (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.evalGtIdentity SubmonoidCondition_8 (ValInvImpTheory.powIdentity_2 le_rfl) le_rfl))).trans ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (k := 9 * 3) (by decide)).trans
    ((MixedShimuraBounds.powBoundInProof_22 G.tosubmoduleCompletion 3 _).trans ((Function.iterate_add_apply F 3 5 R).ge.trans (MixedShimuraBounds.powBoundInProof_28 G.tosubmoduleCompletion (by decide) R))))
end MixedShimuraBounds.C
