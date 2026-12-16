import P.MixedShimuraVarieties.MixedCaseAssembly.IdealEqLog
import P.MixedShimuraVarieties.LieAlgebraLifts.ExistsFilterChart
import P.MixedShimuraVarieties.LieAlgebraLifts.SubMembershipValuationPrimes
import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt2

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Module Matrix Metric Filter Topology MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData OpensDifferentiableAtToMulData MvPolynomialMetricCondition Pt)
open OptimalSubvarieties (PrimesPminLogPminData.mono PrimesPminLogPminData.depGt detNeAlgebraMap)
open OptimalSubvarieties.N (analyticOnNhdBall_2 ballGt ballIff restrictImpl_2 preimageDifferentiable valueNeZero_13 evalMonomialMonomialGt wSubsetX_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}

theorem pEqZ (x₀ : LieCanonicalHeightsAddBoundGraphData) (h : p ∈ B.X r) (h' : z ∈ B.X r) (e : contDiffAtEqFderiv p = contDiffAtEqFderiv z) : p = z := by
  have c := ((x₀.ch B.D).1 _ N.EventuallyNhdsIffBallGermTheory.y0Impl).2
  have u := (x₀.aut B.D).2.2 _ N.EventuallyNhdsIffBallGermTheory.y0Impl
  have e' : B.D.co B.D.y₀ p.2 = B.D.co B.D.y₀ z.2 := funext fun i => congrFun e (.inr i)
  exact Prod.ext (Matrix.ext fun i j => congrFun e (.inl (i, j)))
    ((u.2.2.2 _ _ ((x₀.aut B.D).1 _ (u.2.1 _ (c _ h'.2).1)) (c _ h'.2).2.1).1 _ (e' ▸ (c _ h.2).2.1))
theorem recBallGt (h : MetricBallCondition x) : OpensDifferentiableAtToMulData fun t => contDiffAtEqFderiv (x t) := Sum.rec h.1.1 h.2.1
theorem ballInProof_3 (h : MetricBallCondition x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem differentiableOnPiBallGt (h : MetricBallCondition x) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) : OpensDifferentiableAtToMulData fun t => θ (x t).2 := fun i =>
  let ⟨_, u, v⟩ := (b.differentiableAtGtTop i).1
  (u.comp (differentiableOn_pi.2 h.2.1) fun t m => ⟨_, h.2.2.1 t m, rfl⟩).congr fun t m => v _ (h.2.2.1 t m)
theorem submoduleSubmoduleMembership (x₀ : LieCanonicalHeightsAddBoundGraphData) (expLeNorm : IsOpenIsConnectedCondition_2) (h : MetricBallCondition x) {P : B.P r → Prop} (hP : ∀ᶠ t in 𝓝 0, P (x t)) : ∃ x' : ℂ → B.P r, MetricBallCondition x' ∧
    x 0 = x' 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (x' t)) ∧ (∀ n, MvPolynomialMetricCondition n (fun t => contDiffAtEqFderiv (x t)) → MvPolynomialMetricCondition n fun t => contDiffAtEqFderiv (x' t)) ∧
      ∀ l p, SubSubmoduleCondition l p → (∀ t ∈ ball (0 : ℂ) 1, x' t ∈ submoduleSubmodule l p) → ∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l p := by
  obtain ⟨ρ, r1, r2⟩ := restrictImpl_2 hP
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  refine ⟨fun t => x (ρ * t), ⟨⟨preimageDifferentiable h.1.1 fun t h => (r1 t h).2, fun t a => h.1.2 _ (r1 t a).2⟩, preimageDifferentiable h.2.1 fun t h => (r1 t h).2,
    fun t a => h.2.2.1 _ (r1 t a).2, ?_⟩, by simp, fun t a => (r1 t a).1,
    fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun l p a b t m => ?_⟩
  · by_contra! a
    obtain ⟨t, t1, t2⟩ := h.2.2.2
    exact t2 (pEqZ x₀ (ballInProof_3 h t t1) (ballInProof_3 h 0 z0) (funext fun i => (analyticOnNhdBall_2 (recBallGt h) i).eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => contDiffAtEqFderiv (x 0) i) analyticOnNhd_const (convex_ball _ _).isPreconnected z0
      ((r2 (x · = x 0) (by simpa using a)).mono fun s e => by simp only [e]) t1))
  · obtain ⟨_, rfl, e⟩ := expLeNorm g r B Unit (ball 0 1) (fun w => x (w ())) {submoduleSubmodule l p} isOpen_ball
      ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (analyticOnNhd_pi_iff.2 fun i => ballGt (analyticOnNhdBall_2 (recBallGt h) i))
      (Set.image_subset_iff.2 fun _ hw => ballInProof_3 h _ (ballIff.1 hw)) (Set.countable_singleton _) (fun _ e => ⟨l, p, a, e⟩)
      ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually
        (p := (x · ∈ ⋃₀ {submoduleSubmodule l p})) (by simpa using r2 (x · ∈ submoduleSubmodule l p) b)⟩
    exact e ⟨fun _ => t, ballIff.2 m, rfl⟩
theorem minpolyIdentityGt_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (l2Impl : MinpolyIdentityIsOpenCondition) (h : MetricBallCondition x) (n : SubSubmoduleCondition l (x 0)) (s : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) :
    MvPolynomialMetricCondition (0 + minpolyIdentity l (x 0)) fun t => contDiffAtEqFderiv (x t) := by
  obtain ⟨-, e, -, 𝒬, q1Impl, q2Impl⟩ := l2Impl g r B l _ n
  rw [← e]
  exact N.finrankInProof_10 (S := {u | ∃ z ∈ submoduleSubmodule l (x 0), u = Sum.elim Empty.elim (contDiffAtEqFderiv z)}) a.G.f.conjInProof_34 (w := fun _ => Empty.elim) (·.elim)
    (recBallGt h) (fun j => (j 0).elim) (fun t m => ⟨_, s t m, rfl⟩) fun Δ u => q2Impl Δ fun P m => u _ (N.evalMembership_3 N.inrGt_9 P) (by
      rintro _ ⟨z, w, rfl⟩; exact q1Impl P m z w)
theorem minpolyIdentityBound_4 (l1 : LieMinpolyIdentityCondition) (h : SubSubmoduleCondition l p) (h' : SubSubmoduleCondition k p) (s : submoduleSubmodule l p ⊆ submoduleSubmodule k p) : minpolyIdentity l p ≤ minpolyIdentity k p :=
  ((((((l1 g r B).2 l p).2 h).2.2.2 k h').2.2.2.1 s).trans_eq (by rw [inf_comm])).trans ((((l1 g r B).2 k p).2 h').2.2.2 l h).2.2.1
theorem submoduleSubmoduleInclusion_6 (h : l ≤ k) : submoduleSubmodule l p ⊆ submoduleSubmodule k p := fun _ u => ⟨OptimalSubvarieties.submoduleSubmoduleInclusion h.1 _ u.1, submoduleSubmoduleInclusion h.2 u.2⟩
theorem minpolyIdentityEqFinrank (a : SubmoduleFrameSubalgebraEmbGraphData) (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) (h : SubSubmoduleCondition l p) : SubSubmoduleCondition (detNeAlgebraMap g 𝔲 ⊔ l.1, l.2) p ∧
    minpolyIdentity (detNeAlgebraMap g 𝔲 ⊔ l.1, l.2) p + OptimalSubvarieties.minpolyIdentity (detNeAlgebraMap g 𝔲 ⊓ l.1) p.1 = minpolyIdentity l p + OptimalSubvarieties.minpolyIdentity (detNeAlgebraMap g 𝔲) p.1 := by
  have nu := (((a.l.extInProof_3 g r).2.2 _ h.1.1).2.2.2.2.2 𝔲 subIsSymm).2.1
  obtain ⟨m1, prodEqMul⟩ := ((a.l.extInProof_12 g r _ _ nu).2.2.2.1 _ h.1).2.2.2.2 (OptimalSubvarieties.N.normalizerBound a.l 𝔲 h.1.2.1)
  have e : natDegreeNeEval_2 (detNeAlgebraMap g 𝔲 ⊔ l.1) = natDegreeNeEval_2 l.1 := le_antisymm ((lieSubalgebraLieSpanMonoLe ((sup_le_sup_right (nonnegativeBound_5 a nu.2.1).1 _).trans
    (nonnegativeEqFactorialBound a h.1.2.1).le)).trans (factorialBoundBound a)) (lieSubalgebraLieSpanMonoLe le_sup_right)
  have maxLeMaxRightMap := (normalizerBound_2 a m1).2.1
  have modelInProof := (normalizerBound_2 a h.1).2.1
  refine ⟨⟨m1, h.2⟩, ?_⟩
  rw [minpolyIdentityIdentity a h.1.2.1, minpolyIdentityIdentity (l := (detNeAlgebraMap g 𝔲 ⊔ l.1, l.2)) a m1.2.1, show natDegreeEqQ (B := B) (detNeAlgebraMap g 𝔲 ⊔ l.1, l.2) = natDegreeEqQ l by
    simp only [natDegreeEqQ, inrGtEqMatrix, e]]
  rw [e] at maxLeMaxRightMap
  dsimp only
  omega
theorem botGtMul {κ κ' κ₂ : Type} {u : κ → ℂ} {v : κ' → ℂ} {w : κ₂ → ℂ} {i₀ j₀} (hu : u i₀ ≠ 0) (hvImpl : v j₀ ≠ 0) (h : OptimalSubvarieties.IsAlgebraicDetIdentityCondition ⊥ u w) :
    OptimalSubvarieties.IsAlgebraicDetIdentityCondition ⊥ (fun i : κ × κ' => u i.1 * v i.2) fun i : κ₂ × κ' => w i.1 * v i.2 := fun c₀ c => by
  have m : ∀ i j : κ × κ', u i.1 * v i.2 / (u j.1 * v j.2) ∈ OptimalSubvarieties.detIdentity_2 ⊥ fun i : κ × κ' => u i.1 * v i.2 := fun i j =>
    (le_sup_right (a := (⊥ : Subfield ℂ))) (Subfield.subset_closure ⟨j, i, rfl⟩)
  have le : OptimalSubvarieties.detIdentity_2 ⊥ u ≤ OptimalSubvarieties.detIdentity_2 ⊥ fun i : κ × κ' => u i.1 * v i.2 := sup_le bot_le (Subfield.closure_le.2 fun _ ⟨i, j, e⟩ => by
    rw [e, ← mul_div_mul_right _ _ hvImpl]; exact m (j, j₀) (i, j₀))
  rw [mul_div_mul_comm, ← mul_div_mul_left (v c.2) _ hu]
  exact ((h c₀.1 c.1).ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ) (RingHom.injective _) rfl).mul
    (isAlgebraic_algebraMap (⟨_, m (i₀, c.2) (i₀, c₀.2)⟩ : OptimalSubvarieties.detIdentity_2 ⊥ _))

set_option maxHeartbeats 800000 in
theorem infinitePlaceInProof_11 (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (finsuppAntidiagIffDegree : ModelSubmoduleSubmoduleCondition) (as : BaseMetricCondition) (al : MatrixOptCondition) : InfinitePlaceClosedCondition_3 := fun g =>
    PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (al g)) (PrimesPminLogPminData.depGt (as g) (finsuppAntidiagIffDegree g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, finsuppAntidiagIffDegree⟩ r 𝔲 D h3 B κ _ θ finiteSet hb V Z x₁ hV hx hO hZImpl hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.extInProof_2 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.evalIffFilter hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := finsuppAntidiagIffDegree r 𝔲 D h3 B κ θ finiteSet hb
  replace al := al r 𝔲 D h3 B κ θ finiteSet hb
  have c1 := OptimalSubvarieties.N.compOfEqDifferentiableAtGt a.b hx.1 M
  obtain ⟨x, hT, e0, h1, h3Impl, h4⟩ := submoduleSubmoduleMembership x₀ expLeNorm hx (P := fun p => ((OptimalSubvarieties.co M p.1 (none, c₀) ≠ 0 ∧ OptimalSubvarieties.optionEquivLeftEqZero D.α (OptimalSubvarieties.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, OptimalSubvarieties.optionEquivLeftEqZero Z.β (OptimalSubvarieties.co M p.1) i ≠ 0 ∧ OptimalSubvarieties.optionEquivLeftEqZero Z.β' (OptimalSubvarieties.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((valueNeZero_13 c1 hc).and (valueNeZero_13 (evalMonomialMonomialGt c1 D.α) hi)).and (valueNeZero_13 (differentiableOnPiBallGt hx hb) hj)).and
      ((eventually_all.2 fun i => (valueNeZero_13 (evalMonomialMonomialGt c1 Z.β) (hO.2 i).1).and (valueNeZero_13 (evalMonomialMonomialGt c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) hZImpl)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, intermediateFieldIdentity (OptimalSubvarieties.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ intermediateFieldIdentity D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ finiteSet hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := OptimalSubvarieties.N.compOfEqDifferentiableAtGt a.b hT.1 M
  have c3Impl : OpensDifferentiableAtToMulData fun t => intermediateFieldIdentity D.θ θ (x t) := fun i => (evalMonomialMonomialGt c2 D.α i.1).fun_mul (differentiableOnPiBallGt hT hb i.2)
  replace c2 : OpensDifferentiableAtToMulData fun t => intermediateFieldIdentity (OptimalSubvarieties.co M) θ (x t) := fun i => (c2 i.1).fun_mul (differentiableOnPiBallGt hT hb i.2)
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := OptimalSubvarieties.N.dimGt a.G m c3Impl fun t h => ⟨ballInProof_3 hT t h, (n0 t h).2⟩
  have ofNatCond : OpensDifferentiableAtToMulData fun t => totalDegreeEqAeval (intermediateFieldIdentity D.θ θ) (i₀, j₀) (x t) := fun i => (c3Impl i).fun_div (c3Impl _) fun t h => (n0 t h).2
  have ofNatCond_2 : OpensDifferentiableAtToMulData fun t => totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have hValuationEqMax := (a.G.f.conjInProof_17 _ _ _ _ _ ofNatCond ofNatCond_2 submoduleInProof_20).2 fun j => OptimalSubvarieties.N.ballEqZero a.k ofNatCond (f := fun t => totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => ofNatCond_2 j) fun t ht => OptimalSubvarieties.N.isAlgebraicGt_2 (x := intermediateFieldIdentity D.θ θ (x t)) (n0 t ht).2 (botGtMul (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.conjInProof_11 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have ackBound_2 := a3 _ _ (minpolyIdentityGt_2 a l2Impl hT a1 a2) hValuationEqMax
  have a4Impl := a3 _ _ (h3Impl _ (hr l a1 (h4 _ _ a1 a2))) hValuationEqMax
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have morSubalgebraEndGt := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := wSubsetX_2 w1Impl.1 w2Impl
  obtain ⟨n1, n2Impl⟩ := minpolyIdentityEqFinrank a D.symm a1
  obtain ⟨toNNRealSubmodule, powBoundInProof_3⟩ := minpolyIdentityEqFinrank a D.symm (submoduleSubmoduleIdentity_4 a a1 (nm _ m0)).1
  have addLePow := minpolyIdentityBound_4 l1 toNNRealSubmodule (submoduleSubmoduleIdentity_4 a n1 (nm _ m0)).1 (submoduleSubmoduleInclusion_6 ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have mulLePow_4 := OptimalSubvarieties.minpolyIdentityBound (inf_le_inf_left (detNeAlgebraMap g 𝔲) (inf_le_left (a := l) (b := lieInProof_2 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, w1Impl, w2Impl, submoduleExpSym V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := submoduleExpSym _ (al _ _ n1 le_sup_left).1.1 (fun t h => xMembership (submoduleSubmoduleInclusion_6 (l := l) (k := (detNeAlgebraMap g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have coreInProof_4 := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have hMulEqLeTrans := (submoduleSubmoduleIdentity_2 traceMemSpan l1 D.symm (OptimalSubvarieties.baseVarInProof_2 a.l u) (subMembershipLePow x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have hDepthEqBy := morSubalgebraEndGt τ (wSubsetX_2 w1Impl.1 hτ)
  have hMulIdentityEqAckMonoRight := morSubalgebraEndGt _ m0
  rw [← show τ = valuationStrictBound γ δ z from e] at hMulEqLeTrans
  simp only [aevalIdentity_2]
  omega
end MixedShimura.J
