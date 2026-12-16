import P.MixedShimuraVarieties.MixedLieSubalgebras.PosLinMonLinData

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Matrix Metric MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData MvPolynomialMetricCondition)
open OptimalSubvarieties (detNeAlgebraMap baseVarInProof PrimesPminLogPminData.mono PrimesPminLogPminData.depGt mvPolynomialIdentity_2)
open OptimalSubvarieties.N (wSubsetX_2 ackMembershipMembership invNeZeroSmulSmul mvPolynomialIdentity_25)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {κ κ' S : Type} (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (h3 : 3 ∣ M)
include a x₀ traceMemSpan l1 h3

theorem ringHomBound (l2Impl : MinpolyIdentityIsOpenCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {l : B.L r} {z : B.P r} (n : SubSubmoduleCondition l z) (s : submoduleSubmodule l z ⊆ aevalIdentity_2 M 𝔲 z) :
    submoduleSubmodule l z ⊆ submoduleSubmodule (lieInProof_2 𝔲 z) z := by
  obtain ⟨⟨Ω, Φ, c1, c2, c3Impl, -, ofNatCond, ofNatCond_2, -⟩, -⟩ := l2Impl g r B l z n
  obtain ⟨n1, n2Impl, -⟩ := ((l1 g r B).2 _ _).2 n
  have := countableMemPts (B := B) (r := r)
  have t := fun (γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n) (h : baseVarInProof γ.1 ∧ γ.2 ∈ B.D.subMembership 3) => submoduleSubmoduleIdentity_2 traceMemSpan l1 subIsSymm h.1 h.2 (n2Impl n1)
  obtain ⟨_, ⟨γ, u, rfl⟩, v⟩ := expLeNorm g r B _ Ω Φ ((fun γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n => valuationStrictBound γ.1 γ.2 '' submoduleSubmodule (lieInProof_2 𝔲 z) z) ''
    {γ | baseVarInProof γ.1 ∧ γ.2 ∈ B.D.subMembership 3}) c1 (c2.isConnected ⟨0, c3Impl⟩) ofNatCond_2 (ofNatCond.le.trans n2Impl) ((Set.to_countable _).image _)
    (Set.forall_mem_image.2 fun γ u => ⟨_, _, (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 subIsSymm _ (t γ u).1).1).1, (t γ u).2.1⟩)
    ⟨0, c3Impl, Filter.eventually_of_mem (c1.mem_nhds c3Impl) fun w m => let ⟨γ, u, δ, v, p, o, e⟩ := s (ofNatCond.le ⟨w, m, rfl⟩)
      ⟨_, ⟨(γ, δ), ⟨OptimalSubvarieties.baseVarInProof_2 a.l u, subMembershipLePow x₀.lv _ h3 v⟩, rfl⟩, p, o, e.symm⟩⟩
  replace v := (ofNatCond.ge.trans v).trans (t γ u).2.1.le
  exact v.trans (statement_eq_proof_type a l1 subIsSymm (t γ u).1 (v n1) (t γ u).2.2.le).le

theorem top [Fintype κ] {c₀ 𝒯} (hg : OptimalSubvarieties.ValuationCondition g M c₀ 𝒯) (D : OptimalSubvarieties.distLeAdd g r M 𝔲) {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} (n0 : ∀ y ∈ B.D.X, θ y ≠ 0)
    (M0 : 0 < M) {Θ : B.P r → κ' → ℂ} (finsuppAntidiagIffDegree : ∀ x ∈ B.X r, ∀ z ∈ B.X r, IdealIndRenameBindData (Θ x) (Θ z) ↔ z ∈ fixedFieldMemIcc M (submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) x))
    (morSubalgebraEndGt : ∀ p ∈ B.X r, dim (B.X r) (isHomogeneousIdentity Θ) (aevalIdentity_2 M 𝔲 p) + Module.finrank ℚ 𝔲 = minpolyIdentity (lieInProof_2 𝔲 p) p)
    (cl : ∀ W, ClosedImpl (B.X r) (isHomogeneousIdentity Θ) W → ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) W)
    (co : ∀ γ, baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, SubInfinitePlaceBasicTagCases (B.X r) (isHomogeneousIdentity Θ) fun x z => x ∈ B.X r ∧ z = valuationStrictBound γ δ x)
    (ju : ∀ V (Z : OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲) (x : ℂ → B.P r), ClosedImpl (B.X r) (isHomogeneousIdentity Θ) V → MetricBallCondition x → (x 0).1 ∈ Z.idealMvPowerSeries →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, SubSubmoduleCondition l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) →
        MvPolynomialMetricCondition (1 + minpolyIdentity (l ⊓ lieInProof_2 𝔲 (x 0)) (x 0)) fun t => contDiffAtEqFderiv (x t)) → ClosedConditionDimCondition (B.X r) Θ (aevalIdentity_2 M 𝔲) V (x 0))
    {PP c} (red : ∀ z ∈ B.X r, ∃ γ, baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, mvPowerSeries PP c (valuationStrictBound γ δ z)) {Q : S → ℕ → B.P r → Prop}
    (hC : PosLinMonLinData (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) 𝔲 PP c Q) (e : ℕ) {V} (hV : ClosedImpl (B.X r) (isHomogeneousIdentity Θ) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s (k N : ℕ) (Y : ℝ) (F : Finset (B.P r)), 1 ≤ Y → N ≤ Y → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (isHomogeneousIdentity Θ) (aevalIdentity_2 M 𝔲 p) = k ∧
      ∀ z ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) p, ∀ γ, baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, Q s ((N + 2) ^ (e + 1)) (valuationStrictBound γ δ z)) →
      (∀ p ∈ F, ∀ q ∈ F, IdealIndRenameBindData (Θ p) (Θ q) → p = q) → C * Y ^ ε < F.card → ∃ p ∈ F, ClosedConditionDimCondition (B.X r) Θ (aevalIdentity_2 M 𝔲) V p := by
  classical
  have submoduleInProof_8 := a.b.extInProof_2 g r M c₀ 𝒯 hg
  have tr : ∀ γ, baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, ∀ W, ClosedImpl (B.X r) (isHomogeneousIdentity Θ) W → ClosedImpl (B.X r) (isHomogeneousIdentity Θ) (valuationStrictBound γ δ '' W) ∧
      (Subvariety (B.X r) (isHomogeneousIdentity Θ) W → Subvariety (B.X r) (isHomogeneousIdentity Θ) (valuationStrictBound γ δ '' W)) ∧
        dim (B.X r) (isHomogeneousIdentity Θ) (valuationStrictBound γ δ '' W) = dim (B.X r) (isHomogeneousIdentity Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.conjInProof_25 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show evalDistinct (fun x z => x ∈ B.X r ∧ z = valuationStrictBound γ δ x) W = valuationStrictBound γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (wSubsetX_2 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => submoduleSubmoduleIdentity_2 (γ := γ) (δ := δ) (x := x) (B := B) traceMemSpan l1 D.symm i d h
  obtain ⟨Γ, hΓ⟩ := submoduleInProof_8.fin
  obtain ⟨T, t1, t2⟩ := submoduleZModEqAlg (subMembershipLePow x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := a.b.conjInProof_11 g r M c₀ 𝒯 hg 𝔲 D
  let J := {i : (SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n) × OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲 | i ∈ ((Γ : Set _) ×ˢ T) ×ˢ 𝒮 ∧ baseVarInProof i.1.1 ∧ i.1.2 ∈ B.D.subMembership 3}
  have : Fintype J := (((Γ.finite_toSet.prod t1).prod s0).subset fun _ h => h.1).fintype
  choose Z hZImpl using fun i : J => OptimalSubvarieties.N.subgroupMembership_5 a.G a.l submoduleInProof_8 i.1.2 i.2.2.1
  choose f f1 f2 using fun i : J => OptimalSubvarieties.N.evalEqZero_10 (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) {z ∈ valuationStrictBound i.1.1.1 i.1.1.2 '' V | z.1 ∈ (Z i).Z}
  choose C hC using fun i : J => hC (f i) (ε / (e + 1 : ℕ)) (fun P m => (f1 i P m).1) (by positivity)
  refine ⟨|∑ i, C i| * 3 ^ ε, fun s k N Y F hMap_4 hNLeY h1 h2 h4 => ?_⟩
  obtain ⟨i, F', u1, primrecGtUnpair, wittVector⟩ := OptimalSubvarieties.N.logPos_2 (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (ε / (e + 1 : ℕ))) C (fun i p => ∃ q ∈ B.X r,
      IdealIndRenameBindData (Θ p) (Θ q) ∧ minpolyIdentity (lieInProof_2 𝔲 q) q = minpolyIdentity (lieInProof_2 𝔲 p) p ∧ (valuationStrictBound i.1.1.1 i.1.1.2 q).1 ∈ (Z i).idealMvPowerSeries ∩ (Z i).Z ∧
        mvPowerSeries PP c (valuationStrictBound i.1.1.1 i.1.1.2 q) ∧ Q s ((N + 2) ^ (e + 1)) (valuationStrictBound i.1.1.1 i.1.1.2 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := wSubsetX_2 hV a1
    obtain ⟨W, b1Impl, b2Impl⟩ := s1 _ m.1
    obtain ⟨b3Impl, -, -, _, -, b4Impl⟩ := s2 W _ b2Impl
    obtain ⟨z, z1Impl, z2Impl⟩ : ∃ z ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) p, z.1 ∈ W.Z := ⟨(_, p.2), ⟨(((a.l.extInProof_3 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (b4Impl.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => AdelicGaloisAction.degreeOfEqMinpoly B.e (B.π τ) p.2)
        (by ext i j; simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.distBound_6])) (TorCondition.yMemSubmoduleSubmodule (filterMembership m))⟩, (b4Impl.self_of_nhdsWithin m.1).2⟩
    obtain ⟨powMemAddSubmonoid, -, finCasesExacts⟩ := subfieldInProof_23 a l1 D.symm m z1Impl
    obtain ⟨γ, g1, δ, g2, continuousLinearMapInProof⟩ := red z powMemAddSubmonoid
    obtain ⟨⟨γ', subgroupInProof_2, decayLog, liftExistsNatGe⟩, δ', impLieMem, subDep_3, finrankPosTransLe⟩ := And.intro (hΓ γ g1).2 (t2 δ g2)
    obtain ⟨q1Impl, -, q2Impl⟩ := mm _ (OptimalSubvarieties.baseVarInProof_2 a.l liftExistsNatGe) _ (subMembershipLePow x₀.lv _ h3 finrankPosTransLe) z powMemAddSubmonoid
    have q3Impl := hZImpl ⟨((γ', δ'), W), ⟨⟨subgroupInProof_2, impLieMem⟩, b1Impl⟩, decayLog, subDep_3⟩ _ liftExistsNatGe _ ⟨b3Impl z1Impl.1, z2Impl⟩
    refine ⟨⟨((γ', δ'), W), ⟨⟨subgroupInProof_2, impLieMem⟩, b1Impl⟩, decayLog, subDep_3⟩, _, q1Impl, (finsuppAntidiagIffDegree p m _ q1Impl).2 ⟨_, liftExistsNatGe, _, finrankPosTransLe, z, z1Impl, rfl⟩, q2Impl.trans finCasesExacts, ?_⟩
    rw [← mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l liftExistsNatGe) decayLog _ _ powMemAddSubmonoid]
    refine ⟨q3Impl, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨continuousLinearMapInProof, a3 z z1Impl γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity), mul_assoc,
        ← Real.mul_rpow (by positivity) (by linarith)]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le) (by positivity)
        (abs_nonneg _)) h4)
  choose! q q1Impl q2Impl q3Impl q4Impl q5 q6 using primrecGtUnpair
  obtain ⟨i1Impl, i2Impl⟩ := i.2.2
  have idealSpan := fun p m => h1 p (u1 m)
  obtain ⟨x, v1, v2, v3, gLePow⟩ := hC i s (k + Module.finrank ℚ 𝔲) _ (F'.image fun p => valuationStrictBound i.1.1.1 i.1.1.2 (q p)) (Nat.one_le_pow _ _ (by omega))
    (Finset.forall_mem_image.2 fun p m => ⟨q5 p m, fun P o => (f1 i P o).2 _ ⟨⟨_, ackMembershipMembership hV (idealSpan p m).1 (q1Impl p m) (q2Impl p m), rfl⟩, (q4Impl p m).2⟩,
      by rw [(mm _ i1Impl _ i2Impl _ (q1Impl p m)).2.2, q3Impl p m, ← morSubalgebraEndGt p (wSubsetX_2 hV (idealSpan p m).1), (idealSpan p m).2.1], q6 p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, b0Impl, b1Impl⟩ := q2Impl p hp
        obtain ⟨b', b2Impl, b3Impl⟩ := invNeZeroSmulSmul (q2Impl p' hp')
        rw [← subringEqNorm a i1Impl i.1.1.2 (q1Impl p' hp'), ← show _ = valuationStrictBound _ _ (q p') from e, subringEqNorm a i1Impl _ (q1Impl p hp), b1Impl, smul_smul] at b3Impl
        exact ⟨_, mul_ne_zero b2Impl b0Impl, b3Impl⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ i1Impl _ i2Impl V hV).1
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩ := ju _ (Z i) x c1 v1 (e0 ▸ (q4Impl p m).1) (fun t o => by
    have k := f2 i _ (v3 t o)
    have y := ballInProof_3 v1 t o
    obtain ⟨𝓕, y1Impl, y2⟩ := cl _ c1
    obtain ⟨j, hRLeY⟩ := Function.ne_iff.1 (n0 _ y.2)
    refine ⟨y2.ge ⟨y, fun f hf => ?_⟩, y.1, funext fun n => ?_⟩
    · obtain ⟨n, P, maxInProof, -, rfl⟩ := y1Impl hf
      exact k P n maxInProof fun T hT => (y2.le hT.1).2 _ hf
    have maxInProof := (isHomogeneous_monomial (1 : ℂ) ((Z i).deg n)).sub (isHomogeneous_monomial 1 rfl)
    have ofRealInv : ∀ z : B.P r, intermediateFieldIdentity (OptimalSubvarieties.co M) θ z ∘ (·, j) = θ z.2 j • OptimalSubvarieties.co M z.1 := fun z => funext fun _ => mul_comm _ _
    have := k _ _ (maxInProof.rename_isHomogeneous (f := (·, j))) fun T hT => by
      rw [eval_rename, ofRealInv, mvPolynomialIdentity_2 maxInProof, map_sub, ← mvPolynomialIdentity_25, ← mvPolynomialIdentity_25, hT.2.2, sub_self, mul_zero]
    rw [eval_rename, ofRealInv, mvPolynomialIdentity_2 maxInProof, map_sub, ← mvPolynomialIdentity_25, ← mvPolynomialIdentity_25] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hRLeY))) gLePow
  obtain ⟨-, b1Impl, b2Impl⟩ := tr _ (OptimalSubvarieties.baseVarInProof_3 a.l i1Impl) _ (inv_mem i2Impl) W w1Impl.1
  have pm := wSubsetX_2 hV (idealSpan p m).1
  refine ⟨p, u1 m, _, b1Impl w1Impl, ackMembershipMembership (b1Impl w1Impl).1 ⟨_, w2Impl, e0 ▸ subringEqNorm a i1Impl _ (q1Impl p m)⟩ pm (invNeZeroSmulSmul (q2Impl p m)),
    Set.image_subset_iff.2 fun z o => (submoduleExpSym o).elim fun z' h => ?_, submoduleInProof_20.trans b2Impl.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, subringEqNorm a i1Impl _ (wSubsetX_2 hV h.1)]
    exact h.1
  · obtain ⟨b3Impl, -, b4Impl⟩ := mm _ (OptimalSubvarieties.baseVarInProof_3 a.l i1Impl) _ (inv_mem i2Impl) z (wSubsetX_2 w1Impl.1 o)
    have pointSubmoduleLePow := (mm _ i1Impl _ i2Impl _ (q1Impl p m)).2.2
    rw [e0] at pointSubmoduleLePow
    have := And.intro (And.intro (morSubalgebraEndGt _ b3Impl) (morSubalgebraEndGt z (wSubsetX_2 w1Impl.1 o))) (And.intro (And.intro (morSubalgebraEndGt p pm) (morSubalgebraEndGt _ (wSubsetX_2 w1Impl.1 w2Impl)))
      (And.intro (hValuationEqMax z o) (q3Impl p m)))
    omega
omit traceMemSpan l1 h3

theorem monoDepGt_2 (y₀ : SubgroupZModSpanIdentityDerivation) (l2Impl : MinpolyIdentityIsOpenCondition) (ltMinMin : MemPtsSubgroupZModCondition) (conjInProof_23 : SubgroupZModMemPtsCondition_2) : IntCardCondition := fun am traceMemSpan _ l1 expLeNorm finsuppAntidiagIffDegree fderivGt al two ju cn => by
  have key : ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∀ r 𝔲 (D : OptimalSubvarieties.distLeAdd g r M 𝔲), 3 ∣ M → ∀ (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (al g)) (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (finsuppAntidiagIffDegree g) (fderivGt g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨finsuppAntidiagIffDegree, fderivGt⟩, ju⟩ r 𝔲 D h3 B κ _ θ finiteSet hb => show (∀ V (ε : ℝ), ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity D.θ θ)) (aevalIdentity_2 M 𝔲 p) = k ∧
          OptimalSubvarieties.ThetaGaloisOrbits.LieTCondition 𝔲 N s.1 p.1 ∧ mulIdentity B.E N (B.filterInProof_4 p) (B.filterInProof_4 s)) → (∀ p ∈ F, ∀ q ∈ F, IdealIndRenameBindData (intermediateFieldIdentity D.θ θ p) (intermediateFieldIdentity D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, ClosedConditionDimCondition (B.X r) (intermediateFieldIdentity D.θ θ) (aevalIdentity_2 M 𝔲) V p) ∧ ClosedDimCondition (B.X r) (intermediateFieldIdentity D.θ θ) (aevalIdentity_2 M 𝔲) (EncArrTopEncData M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, mvPowerSeries PP (min c₀ c₁) (valuationStrictBound γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.extInProof_8 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => OptimalSubvarieties.N.hcMulLeMulOfNonnegRight c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.conjInProof_19 _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, q1Impl, q2Impl⟩ := fderivGt r 𝔲 D h3 B κ θ finiteSet hb
    have evalEqSuccAbove := fun S Q => top (S := S) (Q := Q) a x₀ traceMemSpan l1 h3 hg D hb.model.ne M0 (finsuppAntidiagIffDegree r 𝔲 D h3 B κ θ finiteSet hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ finiteSet hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((q1Impl ⊤).1 W).1 h).1) q2Impl (ju r 𝔲 D h3 B κ θ finiteSet hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := mulLePow_8 a l1 D.symm x₀ y₀ traceMemSpan two q
      refine (evalEqSuccAbove _ _ (twoOffGt a x₀ l1 D.symm q y₀ two (a.b.extInProof_2 g r M _ _ hg) hb fun β _ δ ε hε => chartSubgroupEq a x₀ l1 l2Impl c0 hε ltMinMin conjInProof_23 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin⟩ := hF p m
      exact (nb _ s hs p (wSubsetX_2 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, gLePow, isDedekindDomainHeightOneSpectrum, Nat.cast_le.2 (Nat.le_floor v6), hCardEqCardFin⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, rangePolynomialIdentityLe w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (evalEqSuccAbove _ _ (submoduleSubmoduleGt_2 a l1 D.symm fun β _ δ ε hε => toSubtypeValuationIdentity c0 hε ltMinMin cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, gLePow⟩ := hF p m
    obtain ⟨z1Impl, z2Impl, -⟩ := subfieldInProof_23 a l1 D.symm (wSubsetX_2 hV v) u
    rw [aevalIdentity_2, ← z2Impl] at gLePow
    obtain ⟨γ₀, g1, δ₀, g2, w, continuousLinearMapInProof, subgroupInProof_2⟩ := gLePow.le (xMembership ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z z1Impl).1).1).1)
    obtain ⟨w1Impl, w2Impl, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w continuousLinearMapInProof
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((traceMemSpan g r B).1 γ₀ (OptimalSubvarieties.baseVarInProof_2 a.l g1) δ₀ (subMembershipLePow x₀.lv _ h3 g2)) ((traceMemSpan g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, t3Impl, univPiFinset⟩ := t' l'
    obtain ⟨ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra, -⟩ := t2 w w1Impl
    rw [← show z = valuationStrictBound γ₀ δ₀ w from subgroupInProof_2] at ltOfLeOfNeSubAddCancel powBoundInProof_10 submoduleIffSubalgebra
    obtain ⟨-, t8, t9, -⟩ := univPiFinset z ltOfLeOfNeSubAddCancel
    refine ⟨l'', t8 (powBoundInProof_10 ((((L _ _).1 v2).2 w).1 continuousLinearMapInProof)), rangePolynomialIdentityLe (t3Impl _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (ringHomBound a x₀ traceMemSpan l1 h3 l2Impl expLeNorm D.symm ltOfLeOfNeSubAddCancel (submoduleIffSubalgebra.ge.trans ?_))).trans (submoduleSubmoduleIdentity_2 traceMemSpan l1 D.symm i d z1Impl).2.1.le)⟩
    rintro _ ⟨o, oneMemPow, rfl⟩
    exact gLePow.ge ⟨γ₀, g1, δ₀, g2, o, w2Impl.le oneMemPow, rfl⟩
  exact ⟨fun g => PrimesPminLogPminData.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => PrimesPminLogPminData.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩

end MixedShimura.J
