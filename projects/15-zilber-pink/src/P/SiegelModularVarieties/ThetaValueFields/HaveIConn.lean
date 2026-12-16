import P.SiegelModularVarieties.ThetaValueFields.PowMemSubring
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.PbImpl MvPolynomial

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)} {Γ : Subgroup (submoduleAddSubmonoid G)}
theorem isDomainSubring (hC : SequenceOfBlowupsCondition.AddSubgroupCardCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (hS : IsConnected S) : IsDomain (subringInProof_2 S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (subringInProof_2 S) := (mvPowerSeriesCoeff ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (subringInProof_2 S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, iooCarrier⟩ := a.2
    obtain ⟨G', hG, hDLeG⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => aEqB_27 fun q => (hDLeG q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (aEqB_27 fun p => (iooCarrier p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, b1Impl, b2Impl⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := b2Impl _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((b1Impl s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => inrIdentity γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := submoduleInProof_13 γ) (f := fun w => (s w).1)
        ((withReducibleInProof_5 G _).2 γ ((hc.mem _ ((b1Impl s hs').2 _ (mem_ball_self hr))).2 γ hγ)).1.continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, inrIdentity γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC G d _ h S Γ hc hS.isPreconnected G' (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.intermediateFieldAlgebraicNumbers γ hγ _ ((b1Impl s hs').2 w h1)
    have := congrArg (mvPowerSeriesCoeff ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (hDLeG ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((iooCarrier ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem valueEqZero_859 (hC : SequenceOfBlowupsCondition.AddSubgroupCardCondition) (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (hS : IsConnected S) {ι : Type} [Countable ι] (F : ι → subringInProof_2 S)
    (hF : ∀ p : S, ∃ i, mvPowerSeriesCoeff p (F i) = 0) : ∃ i, F i = 0 := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨r, hr, 𝓑, -, b1Impl, b2Impl⟩ := hc.loc p.1 (hc.mem _ hp).1
  obtain ⟨-, -, s, hs, -⟩ := b2Impl _ hp (mem_ball_self hr)
  obtain ⟨s1, s2⟩ := b1Impl s hs
  choose F' a1 a2 using fun i => (F i).2
  have sub : closedBall p.1 (r / 2) ⊆ ball p.1 r := closedBall_subset_ball (half_lt_self hr)
  have totalDegreeIffEval := dense_iUnion_interior_of_closed (f := fun o : Option ι => o.elim (ball p.1 (r / 2))ᶜ fun i =>
      closedBall p.1 (r / 2) ∩ (fun w => F' i (w, s w)) ⁻¹' {0}) (by
    rintro (_ | i)
    · exact isOpen_ball.isClosed_compl
    · exact ContinuousOn.preimage_isClosed_of_isClosed (fun w hw => (ContinuousAt.comp (g := F' i)
        (f := fun w => (w, s w)) (a1 i _ (s2 w (sub hw))).continuousAt
        (continuousAt_id.prodMk (s1 w (sub hw)).continuousAt)).continuousWithinAt) isClosed_closedBall isClosed_singleton)
    (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases hw : w ∈ ball p.1 (r / 2)
      · obtain ⟨i, hi⟩ := hF ⟨_, s2 w (sub (ball_subset_closedBall hw))⟩
        exact ⟨some i, ball_subset_closedBall hw, (a2 i _).symm.trans hi⟩
      · exact ⟨none, hw⟩))
  obtain ⟨w, h1, h2⟩ := totalDegreeIffEval.exists_mem_open isOpen_ball (nonempty_ball.2 (half_pos hr) : (ball p.1 (r / 2)).Nonempty)
  obtain ⟨_ | i, h3⟩ := Set.mem_iUnion.1 h1
  · exact (interior_subset h3 h2).elim
  refine ⟨i, aEqB_27 fun q => (a2 i q).trans (hC G d _ h S Γ hc hS.isPreconnected (F' i)
    (fun p hp => (a1 i p hp).restrictScalars) ⟨w, s, (s1 w (sub (ball_subset_closedBall h2))).continuousAt, ?_⟩ q q.2)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 h3] with w' h4 using ⟨s2 w' (sub h4.1), h4.2⟩
end

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] {I : submoduleSubmoduleZMod g r M m} {c₀ : toLexInProof g M} {T : Fin (n + 1) → 𝕃}
  {ξ : Fin m → 𝕃} {c Y : ℕ} {MatrixCenDecData : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))}
  {ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)}
theorem subfieldGt_4 (extInProof_30 : IdealMvPolynomialCondition_4) (hP1 : F.colIdentityMemValuationSubring) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (matrixIdentity_5 : LieCondition) (b1Impl : B1Impl) (hA : SubgroupCoreConditionCondition_2) (lw : Lw g M)
    (hT : IsTranscendenceBasis ℚ T) (hξ : ∀ i, ξ i ∈ subringInProof_12 T) (evalEqFderiv : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (G : subgroupInProof_3 g r 𝕃) {l e : ℕ}
    (hl : 0 < l) (hU : ∀ a, submoduleInProof_39 l a → T 0 ^ e * G.U l a ∈ subringInProof_12 T ∧ T 0 ^ e * G.U' l a ∈ subringInProof_12 T)
    (root : ∀ k, G.j (G.ζ l k) = matrixInProof_49 (2 * l) k) (hspImpl : ∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, subfieldInProof_2 G c₀ e l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, subfieldInProof_2 G c₀ e l T ξ (fun a => G.j (s a)) p := by
  classical
  have hM := mPos lw
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × {a : LtImpl (g + r) // submoduleInProof_39 l a} → 𝕃 := Sum.elim ξ fun k => T 0 ^ e * cond k.1 (G.U' l k.2) (G.U l k.2)
  let f : ℂ → ZModTailDistSigData (subgroupEquiv g r) (Fin m) → Fin m ⊕ Bool × {a : LtImpl (g + r) // submoduleInProof_39 l a} → ℂ := fun w q =>
    Sum.elim q.2 fun k => w ^ e * mulNotMemNonunits l c₀ (tj k.1 q.1) k.2
  have hx : ∀ k, x k ∈ subringInProof_12 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a a.2).1, (hU a a.2).2]
  let cls : Γ → Bool → matrixSymplecticGroup (g + r) (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have hAevalIdentity_7 : ∀ γ δ : Γ, cls γ = cls δ → ∀ w, ∀ p ∈ 𝒮, f w (inrIdentity γ.1 p.2) = f w (inrIdentity δ.1 p.2) := by
    intro γ δ e' w p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, inrIdentity]
    · have hq := evalEqFderiv.comapIffValuation.evalEqFderiv.intermediateFieldAlgebraicNumbers δ.1 δ.2 p hp
      have hp' := condDistinct evalEqFderiv b hq
      obtain ⟨-, -, _, h1⟩ := hA g r M lw c₀ (ρ b (γ * δ⁻¹)) (evalEqFderiv.st b _).1 (coreConditionCoeffMembership evalEqFderiv b _)
      have h2 := (h1 _ hp'.1 hp'.2.1 l hl).2 (by rw [map_mul, map_inv]; exact coreCondition_40 (congrFun e' b))
      have h3 := mulIdentity_33 withReducibleInProof_5 evalEqFderiv (γ * δ⁻¹) δ hp
      rw [inv_mul_cancel_right] at h3
      show w ^ e * mulNotMemNonunits l c₀ (tj b (inrIdentity γ.1 p.2).1) a = w ^ e * mulNotMemNonunits l c₀ (tj b (inrIdentity δ.1 p.2).1) a
      rw [h3, inrIdentityEqArithmeticAction withReducibleInProof_5 matrixIdentity_5 evalEqFderiv (γ * δ⁻¹) hq b, h2]
  have logHeightLeFinrank : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvPolynomialInProof_16 (mvPolynomialInProof_26 MatrixCenDecData))) =
      eval (padicIntDistinct w) (mvPolynomialInProof_16 (mvPolynomialInProof_26 MatrixCenDecData)) := fun w => eval_rename _ _ _
  have algebraMapInProof_149 : ∀ w : Option (Fin n) → ℂ, padicIntDistinct (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (finSuccEquivIff.2 fun _ => rfl).symm
  let φ' : subringInProof_12 T →+* ℂ := (G.j.comp (s : 𝕃 →+* 𝕃)).comp (subringInProof_12 T).subtype
  have hvImpl : ∀ a ∈ subringInProof_12 T, val φ' a = G.j (s a) := fun a ha => IntegralClosureBounds.valInProof φ' ha
  obtain ⟨q, hq, e'⟩ := valuationBound_36 extInProof_30 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvPolynomialInProof_16 (mvPolynomialInProof_26 MatrixCenDecData)))
    {a | ∃ q, (padicIntDistinct a.1, q) ∈ 𝒮 ∧ a.2 = f (a.1 0) q}
    (by
      obtain ⟨p, hp⟩ := evalEqFderiv.comapIffValuation.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f _ p.2), p.2, by rwa [algebraMapInProof_149], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [logHeightLeFinrank]; exact (evalEqFderiv.comapIffValuation.evalEqFderiv.mem _ hq).1)
    (fun finsuppStrictBound h0 => by
      rw [logHeightLeFinrank] at h0
      obtain ⟨r', hr, 𝓑, b0Impl, hLocBoundIdentity, b2Impl⟩ := evalEqFderiv.comapIffValuation.evalEqFderiv.loc _ h0
      refine ⟨r', hr, Set.image2 (fun c t w => f (w 0) (inrIdentity (Function.invFun cls c).1 (t (padicIntDistinct w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ b0Impl, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (hLocBoundIdentity t ht).2 (padicIntDistinct w) (ballMembership_4 hr hw)
        have hm' := fun w hw => evalEqFderiv.comapIffValuation.evalEqFderiv.intermediateFieldAlgebraicNumbers _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (padicIntDistinct (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (padicIntDistinct w)) w :=
          ((hLocBoundIdentity t ht).1 _ (ballMembership_4 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => submoduleInProof_13 (Function.invFun cls c).1 (t (padicIntDistinct w)).1) w :=
          DifferentiableAt.comp (g := submoduleInProof_13 (Function.invFun cls c).1) (f := fun w => (t (padicIntDistinct w)).1) w
            ((withReducibleInProof_5 _ _).2 _ ((evalEqFderiv.comapIffValuation.evalEqFderiv.mem _ (hm w hw)).2 _ (Function.invFun cls c).2)).1.differentiableAt d1.fst
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d1.snd i
        · have d3 : DifferentiableAt ℂ (fun w => mulNotMemNonunits l c₀ (tj b (submoduleInProof_13 (Function.invFun cls c).1 (t (padicIntDistinct w)).1)) a) w :=
            DifferentiableAt.comp (g := fun v => mulNotMemNonunits l c₀ (tj b v) a)
              (f := fun w => submoduleInProof_13 (Function.invFun cls c).1 (t (padicIntDistinct w)).1) w
              (analyticAtGt_17 b1Impl b (condDistinct evalEqFderiv b (hm' w hw)).1 (condDistinct evalEqFderiv b (hm' w hw)).2.1 l a).differentiableAt d2
          have mulLePow : DifferentiableAt ℂ (fun w : Fin (n + 1) → ℂ => w 0 ^ e) w := by fun_prop
          simp only [f, Sum.elim_inr, inrIdentity]
          exact mulLePow.fun_mul d3
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := b2Impl _ hq (ballMembership_4 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = inrIdentity γ (t (padicIntDistinct a.1)) from e']
        exact hAevalIdentity_7 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm _ (padicIntDistinct a.1, t (padicIntDistinct a.1)) ((hLocBoundIdentity t ht).2 _ (ballMembership_4 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, primrecGtUnpair, -, u4⟩, hφ⟩ := hspImpl _ hq
      have e0 : ∀ i, a.1 i = val φ (T i) := fun i => (finSuccEquivIff.1 (rfl : padicIntDistinct a.1 = padicIntDistinct a.1) i).trans (finSuccEquivIff.1 u1 i).symm
      refine ⟨φ, hφ, Prod.ext (funext e0) (e.trans (funext ?_))⟩
      rw [e0]
      rintro (i | ⟨_ | _, b⟩)
      exacts [primrecGtUnpair i, (u4 b b.2).1.symm, (u4 b b.2).2.symm])
    φ' (fun b hb => by rw [hvImpl b (aMembership_14 hb), hs b hb])
    (by
      have e1 : (eval (padicIntDistinct fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (mvPolynomialInProof_8 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [padicIntDistinct, mvPolynomialInProof_8, hvImpl _ (IntegralClosureBounds.aMembershipSubringMembershipMem T i), IntegralClosureBounds.commutesSubgroupEquivEq]
      rw [logHeightLeFinrank]
      have hJ0Impl : MatrixCenDecData ≠ 0 := fun hJ0Impl => evalEqFderiv.nd (by rw [hJ0Impl]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) hJ0Impl ?_
      refine IntegralClosureBounds.injectiveInProof_14 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * MatrixCenDecData)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ l k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ l k))
    rw [root]; exact isAlgebraicMatrix (by omega) k)
  have e0 := hvImpl _ (IntegralClosureBounds.aMembershipSubringMembershipMem T 0)
  refine ⟨_, hq, congrArg padicIntDistinct (funext fun i => hvImpl _ (IntegralClosureBounds.aMembershipSubringMembershipMem T i)), fun i => ?_, fun k => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · exact (congrFun e' (.inl i)).symm.trans (hvImpl _ (hξ i))
  · show G.j (s (G.ζ l k)) = _
    rw [hs _ (hz k), root]
  · exact (hvImpl _ (hU a ha).1).symm.trans ((congrFun e' (.inr (false, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
  · exact (hvImpl _ (hU a ha).2).symm.trans ((congrFun e' (.inr (true, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
end

theorem haveIConn_2 (hC : SequenceOfBlowupsCondition.AddSubgroupCardCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hE : IntegralClosureBounds.PtsMatrixCondition) (extInProof_30 : IdealMvPolynomialCondition_4) (hP1 : F.colIdentityMemValuationSubring) (matrixIdentity_5 : LieCondition) (b1Impl : B1Impl) (hA : SubgroupCoreConditionCondition_2)
    (hi : ValuationSubringValueGroupCondition) : CharZeroIsAlgClosedCondition_43 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X₀ Z T ξ ev N c Y MatrixCenDecData 𝒮 Γ ρ D evalEqFderiv p₀ hp₀ hind
  classical
  haveI := isDomainSubring hC withReducibleInProof_5 evalEqFderiv.comapIffValuation.evalEqFderiv evalEqFderiv.comapIffValuation.conn
  have hT := D.mod.basis
  have hξ := subringMembership_37 D
  obtain ⟨e₀, he₀⟩ := powMemSubring_2 hi lw D evalEqFderiv
  let W : Fin (n + 1) → subringInProof_2 𝒮 := fun i => subringInProof_180 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let mvPowerSeriesDegree : MvPolynomial (Fin (n + 1)) ℚ →+* subringInProof_2 𝒮 := eval₂Hom ((coeffEqSupport 𝒮).comp (algebraMap ℚ ℂ)) W
  have hValuationLeOne_2 : ∀ p : 𝒮, (mvPowerSeriesCoeff p).comp mvPowerSeriesDegree = mvPolynomialInProof_87 fun i => p.1.1 (finSuccEquiv n i) := fun p => hom_ext_of_comp_eq fun i => by
    rw [mvPolynomialIdentity_55, RingHom.comp_apply, eval₂Hom_X']; rfl
  have int : ∀ b : subringInProof_2 𝒮, (∀ p : 𝒮, mvPowerSeriesCoeff p b ∈ subringInProof_12 p.1.1) → mvPowerSeriesDegree.IsIntegralElem b := fun b hb => by
    have c1 : Countable (MvPolynomial (Fin (n + 1)) ℚ) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have c2 : Countable (Polynomial (MvPolynomial (Fin (n + 1)) ℚ)) := Cardinal.mk_le_aleph0_iff.1
      (Polynomial.cardinalMk_le_max.trans (by simp))
    obtain ⟨P, hP⟩ := valueEqZero_859 hC evalEqFderiv.comapIffValuation.evalEqFderiv evalEqFderiv.comapIffValuation.conn (ι := {P : Polynomial (MvPolynomial (Fin (n + 1)) ℚ) // P.Monic})
      (fun P => P.1.eval₂ mvPowerSeriesDegree b) fun p => by
        obtain ⟨P, h1, h2⟩ := mvPolynomialIff_7.1 (IntegralClosureBounds.aMemO_2.2 fun O h1 h2 => IntegralClosureBounds.aMemO_2.1 (hb p) O
          (fun o => by simpa using h1 ((finSuccEquiv n).symm o)) h2 : mvPowerSeriesCoeff p b ∈ subringInProof_12 fun i => p.1.1 (finSuccEquiv n i))
        exact ⟨⟨P, h1⟩, by rw [Polynomial.hom_eval₂, hValuationLeOne_2, h2]⟩
    exact ⟨P.1, P.2, hP⟩
  have subtypeRange : ∀ i, mvPowerSeriesDegree.IsIntegralElem (W i) := fun i => int _ fun p => IntegralClosureBounds.aMembershipSubringMembershipMem p.1.1 _
  have iC : ∀ z, IsAlgebraic ℚ z → mvPowerSeriesDegree.IsIntegralElem (coeffEqSupport 𝒮 z) := fun z hz => int _ fun _ => aMembership_14 hz
  let matrixInProof_32 : Fin m → subringInProof_2 𝒮 := fun i => subringInProof_180 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, mvPowerSeriesDegree.IsIntegralElem (matrixInProof_32 i) := fun i => int _ fun p => (subringEqMvPolynomial D evalEqFderiv p.2).2.1 i
  let U : Bool → ℕ → LtImpl (g + r) → subringInProof_2 𝒮 := fun b L a => subringInProof_180 (fun p => mulNotMemNonunits L c₀ (tj b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => mulNotMemNonunits L c₀ (tj b v) a) (f := fun p : TM g r n m => p.2.1)
      (analyticAtGt_17 b1Impl b (condDistinct evalEqFderiv b hp).1 (condDistinct evalEqFderiv b hp).2.1 L a) (analyticAt_fst.comp analyticAt_snd)
  have toFunFinsupp : ∀ b L a E (p : 𝒮), mvPowerSeriesCoeff p (W 0 ^ E * U b L a) = p.1.1 (finSuccEquiv n 0) ^ E * mulNotMemNonunits L c₀ (tj b p.1.2.1) a :=
    fun b L a E p => by rw [map_mul, map_pow]; rfl
  have iU : ∀ b (L k E : ℕ) (a : LtImpl (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k → e₀ k ≤ E →
      mvPowerSeriesDegree.IsIntegralElem (W 0 ^ E * U b L a) := fun b L k E a h1 h2 h3 => int _ fun p => by
    rw [toFunFinsupp, finSuccEquiv_zero]; exact he₀ p p.2 b L k E a h1 h2 (.inr h3)
  obtain ⟨isIntegralInProof_181, φ₀, e1, e2⟩ := evalEqFderiv.pts p₀ hp₀
  have linearIndependentInProof_55 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := intermediateFieldEqAlgebraMap hT φ₀ (by rw [funext (finSuccEquivIff.1 e1)]; exact linearIndependentInProof_55)
  have hjT : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (IntegralClosureBounds.aMembershipSubringMembershipMem T i)).trans (finSuccEquivIff.1 e1 i)
  have hSpecMapIdentity : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := isIntegralElemInProof_2 hE hT.1 mvPowerSeriesDegree (mvPowerSeriesCoeff ⟨p₀, hp₀⟩) j (by
    rw [hValuationLeOne_2]; exact hom_ext_of_comp_eq fun i => by rw [mvPolynomialIdentity_55, RingHom.comp_apply, mvPolynomialIdentity_55, hjT])
  have finsuppStrictBound : p₀.1 (finSuccEquiv n 0) ≠ 0 := by rw [finSuccEquiv_zero]; exact valueNeZero_104 evalEqFderiv hp₀
  have natAbsBound_15 : ∀ (L : ℕ) k, ∃ z : 𝕃, 0 < L → z ∈ subringInProof_12 T ∧ j z = matrixInProof_49 (2 * L) k := fun L k => by
    by_cases hL : 0 < L
    · obtain ⟨z, hz⟩ := h1 _ (iC _ (isAlgebraicMatrix (by omega : 0 < 2 * L) k))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  have existsIsNoetherianNoetherian : ∀ b (L : ℕ) a, ∃ z : 𝕃, 0 < L → j z = mulNotMemNonunits L c₀ (tj b p₀.2.1) a := fun b L a => by
    by_cases hL : 0 < L
    · have nn : 0 ≤ ∑ i, |a (.inr (Fin.natAdd g i))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨z, -, hz⟩ := h1 _ (iU b L (∑ i, |a (.inr (Fin.natAdd g i))|).toNat _ a hL (by
        rw [Int.toNat_of_nonneg nn]; exact le_mul_of_one_le_left nn (by omega)) le_rfl)
      exact ⟨z / T 0 ^ _, fun _ => by rw [map_div₀, hz, toFunFinsupp, map_pow, hjT, mul_div_cancel_left₀ _ (pow_ne_zero _ finsuppStrictBound)]⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose IsIntegralSubgroupCondition z1Impl using natAbsBound_15
  choose V v1 using existsIsNoetherianNoetherian
  let G : subgroupInProof_3 g r 𝕃 := ⟨IsIntegralSubgroupCondition, V false, V true, j, tj false p₀.2.1, tj true p₀.2.1⟩
  refine ⟨G, e₀ r, ⟨by rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext hSpecMapIdentity]; exact isIntegralInProof_181,
    fun L hL => ⟨fun k => (z1Impl L k hL.pos).2, fun a => ⟨v1 false L a hL.pos, v1 true L a hL.pos⟩⟩⟩, rfl, rfl,
    finSuccEquivIff.2 hjT, fun L hL e he => ?_⟩
  have jV : ∀ b a, j (T 0 ^ e * V b L a) = mvPowerSeriesCoeff ⟨p₀, hp₀⟩ (W 0 ^ e * U b L a) := fun b a => by
    rw [toFunFinsupp, map_mul, map_pow, hjT, v1 b L a hL.pos]
  have iVImpl := fun b a (ha : submoduleInProof_39 L a) => iU b L r e a hL.pos (inrLeMul_2 ha) he
  have zMod_34 : ∀ b a, submoduleInProof_39 L a → T 0 ^ e * V b L a ∈ subringInProof_12 T := fun b a ha => by
    obtain ⟨z, q1Impl, q2Impl⟩ := h1 _ (iVImpl b a ha)
    rwa [← j.injective (q2Impl.trans (jV b a).symm)]
  have h3 : ∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, subfieldInProof_2 G c₀ e L T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (mvPowerSeriesCoeff ⟨p, hp⟩)
    have k : ∀ b a, submoduleInProof_39 L a → val ψ (T 0 ^ e * V b L a) = val ψ (T 0) ^ e * mulNotMemNonunits L c₀ (tj b p.2.1) a := fun b a ha => by
      rw [hψ _ (iVImpl b a ha) _ (jV b a), toFunFinsupp, hψ _ (subtypeRange 0) _ (hjT 0)]; rfl
    exact ⟨ψ, ⟨finSuccEquivIff.2 fun i => hψ _ (subtypeRange i) _ (hjT i), fun i => (hψ _ (iX i) _ (hSpecMapIdentity i)).symm,
      fun k => hψ _ (iC _ (isAlgebraicMatrix (by have := hL.pos; omega) k)) _ (z1Impl L k hL.pos).2,
      fun a ha => ⟨k false a ha, k true a ha⟩⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨fun p hp => (h3 p hp).imp fun _ h => h.1, fun p hp e' => ?_, subfieldGt_4 extInProof_30 hP1 withReducibleInProof_5 matrixIdentity_5 b1Impl hA lw hT hξ evalEqFderiv G hL.pos
    (fun a ha => ⟨zMod_34 false a ha, zMod_34 true a ha⟩) (fun k => (z1Impl L k hL.pos).2) h3⟩
  obtain ⟨ψ, ⟨u1, primrecGtUnpair, wittVector, u4⟩, ha⟩ := h3 p hp
  obtain ⟨j', hj'⟩ := intermediateFieldEqAlgebraMap hT ψ (by rw [funext (finSuccEquivIff.1 u1), e']; exact linearIndependentInProof_55)
  obtain ⟨s, hs⟩ := algebraicNumbersIdentity_3 hT j j' fun i => by rw [hj' _ (IntegralClosureBounds.aMembershipSubringMembershipMem T i), finSuccEquivIff.1 u1 i, e', hjT]
  have k : ∀ a ∈ subringInProof_12 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
  have mvPolynomialInProof := (k _ (IntegralClosureBounds.aMembershipSubringMembershipMem T 0)).symm
  exact ⟨s, fun a h => j.injective ((k a (aMembership_14 h)).trans (ha a h)),
    finSuccEquivIff.2 fun i => (k _ (IntegralClosureBounds.aMembershipSubringMembershipMem T i)).trans (finSuccEquivIff.1 u1 i), fun i => (primrecGtUnpair i).trans (k _ (hξ i)).symm,
    fun i => (k _ (z1Impl L i hL.pos).1).trans (wittVector i),
    fun a h => ⟨(k _ (zMod_34 false a h)).trans ((u4 a h).1.trans (congrArg (· ^ e * _) mvPolynomialInProof)),
      (k _ (zMod_34 true a h)).trans ((u4 a h).2.trans (congrArg (· ^ e * _) mvPolynomialInProof))⟩⟩
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
