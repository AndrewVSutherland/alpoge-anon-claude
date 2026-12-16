import P.SiegelModularVarieties.UniformizingMaps.FromRowsFromBlocksZero
import P.SiegelModularVarieties.UniformizingMaps.RangeMembership
import P.MixedShimuraVarieties.MixedCaseAssembly.MvPolynomialDistinct

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix MvPolynomial Filter Topology Metric PureShimura MixedShimura.A SubmoduleFinAttributeCandData
open SiegelModularVarieties.F (totalDegreeEqAeval isHomogeneousIdentity ClosedImpl Subvariety)
open OptimalSubvarieties (PrimesPminLogPminData.mono PrimesPminLogPminData.depGt)
open PureShimura.G (polynomialInProof_15 hom intermediateFieldIdentity_7 analyticOnNhdGtMvPolynomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem evalDistinct_7 (idealIdentity : PureShimura.G.ValuationConditionInlCondition) {D : Dt} {M : ℕ} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (m0 : 0 < M) (maxLeMaxRightMap : 3 ∣ M) (b : D.Base M θ 𝒯)
    (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {y₁} (hy : y₁ ∈ D.X) : ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧ (∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧
      HasDerivAtCondition {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} (fun v => totalDegreeEqAeval θ c₀ (c.pt v)) (fun v => D.natDegreeNeEval_2 (c.pt v)) (D.natDegreeNeEval_2 D.y₀) 1 := by
  obtain ⟨c₀, k, h, H, submoduleExpIdentity_4, a, B, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := idealIdentity D M κ θ 𝒯 m0 maxLeMaxRightMap b c y₁ hy
  refine ⟨c₀, k, h, g1, g2, continuousLinearMapInProof, fun y u v => ?_, isOpen_iff_mem_nhds.2 fun v u => Eventually.and (c.op.1.mem_nhds u.1)
    ((analyticOnNhdGtMvPolynomial (γ := fun v => θ (c.pt v)) (fun i => continuousLinearMapInProof i v u.1) h).continuousAt.eventually_ne u.2), _, inferInstance, some,
    fun v => polynomialInProof_15 θ c₀ h (c.pt v), H, submoduleExpIdentity_4, a, B, fun z u => ?_, fun v u => ?_⟩
  · have := decayLog _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  · obtain ⟨y, y1Impl, y2, hRLeY⟩ := subgroupInProof_2 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
    rw [← (c.bij.2 y y1Impl).2.1] at y2 hRLeY
    exact ⟨_, ⟨(c.bij.2 y y1Impl).1, y2⟩, hRLeY⟩
  obtain ⟨x0, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6⟩ := decayLog v u.1 u.2
  have r := fun i => (continuousLinearMapInProof i v u.1).div (continuousLinearMapInProof c₀ v u.1) x0
  exact ⟨⟨rfl, powBoundInProof_2, powBoundInProof_8, (one_mul _).trans (mul_one _).symm⟩, fun o => o.rec ((analyticOnNhdGtMvPolynomial (γ := fun v => totalDegreeEqAeval θ c₀ (c.pt v)) r h).inv
    (show eval _ h ≠ 0 by rw [intermediateFieldIdentity_7, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)) r, x1, x2Impl, valuePos_6⟩
theorem countableSubmodule_2 {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (f := fun s : Finset V => Submodule.span ℚ (s : Set V)) fun U => IsNoetherian.noetherian U

theorem injectivePolynomialMid (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (j : Jb) (sumMemMap : SubMembershipIsFormCondition) (atlas : OptimalSubvarieties.UniformizingMaps.SymCondition) (autExpIdentity : PureShimura.G.MatrixCondition_13) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition)
    (expLeNorm : IsOpenIsConnectedCondition_2) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) (finsuppStrictBound : InfinitePlaceSubmoduleCondition) (rel : InfinitePlaceSubfieldCondition) (as : BaseMetricCondition) : ClosedConditionSubmoduleCondition_2 := fun g =>
  PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (fderivGt g) (aevalEqZero_6 a sumMemMap fderivGt al g)) (PrimesPminLogPminData.depGt (finsuppStrictBound g) (mvPolynomialDistinct_3 a y rel g))) (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (as g) (atlas g))
    (PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (a.b.conjInProof_8 g)))) fun M m0 ⟨⟨⟨fderivGt, al⟩, finsuppStrictBound, rel⟩, ⟨as, atlas⟩, ⟨c, hMinpolyIdentityPar, valuationLtOne⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b V hV => by
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨⟨finiteSet, finsuppAntidiagIffDegree⟩, q, -⟩ := fderivGt r _ 𝒟 h3 B κ θ 𝒯 b
  have wbImpl : ∀ p ∈ B.X r, ∀ z ∈ submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g ⊥, ⊥) p, z = p := fun p hp z v => by
    obtain ⟨v1, v2⟩ := (submoduleSubmoduleEqSubmodule a sumMemMap 𝒟.symm hp).1 v
    obtain ⟨S, s1, s2⟩ := (((a.l.extInProof_3 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
    exact Prod.ext (by rw [s2, show S = 0 by simpa [OptimalSubvarieties.submoduleMatrix_6] using s1]; simp [OptimalSubvarieties.distBound_6]) v2
  have e : ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) = ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) := funext fun W => propext
    (((q ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => (wbImpl p (OptimalSubvarieties.N.wSubsetX_2 c u) z v).symm ▸ u))
  have e1 : Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) = Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) := by unfold SiegelModularVarieties.F.Subvariety; rw [e]
  obtain ⟨w1Impl, w2Impl⟩ := finsuppStrictBound r _ 𝒟 h3 B κ θ 𝒯 b
  rw [SiegelModularVarieties.F.ClosedConditionIsLeastCondition, e1] at w1Impl
  rw [e, e1] at w2Impl
  obtain ⟨G, -⟩ := subringMatrix_8 a x j g r M M B 1
  have : ∀ l : B.L r, ∃ m, ∀ z, SubSubmoduleCondition l z → minpolyIdentity l z = m := fun l => (em (∃ z, SubSubmoduleCondition l z)).elim
    (fun ⟨z, n⟩ => ⟨_, fun _ n' => uniformPoints_17 a sumMemMap n' n⟩) fun n => ⟨0, fun z u => (n ⟨z, u⟩).elim⟩
  choose mU hU using this
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := @countableSubmodule_2
  have : Countable (SiegelModularVarieties.Lie (g + r)) := (LieSubalgebra.toSubmodule_injective).countable
  obtain ⟨-, -, 𝓗, hH, -, -, co, -⟩ := a.valuationBound g r
  refine ssubsetOfNe a.G.f.submoduleMatrix_25 a.G.f.coeffX_3 a.G.f.coeffX_2 a.G.f.submoduleMatrix_13 a.G.f.conjInProof_17 autExpIdentity (pl := pXImpl) (π := pXImpl (0, B.D.y₀)) (ε := fromBlocks 1 0 0 0) (mU := mU)
    (submoduleInProof_61 := submoduleInProof_61 M ⊥) (SubSubmoduleCondition := SubSubmoduleCondition) (ws := submoduleSubmodule) (fixedFieldMemIcc := fixedFieldMemIcc M) (Ω := G.aMemIntermediateField.X) (pt := G.mvPolynomialEqAeval) finsuppAntidiagIffDegree
    (fun S => exists₂_congr fun l z => and_congr_right fun _ => and_iff_right (botBound a _)) w1Impl w2Impl
    (fun l z n => hU l z n ▸ al r _ 𝒟 h3 B κ θ 𝒯 b l z n) (rel r _ 𝒟 h3 B κ θ 𝒯 b)
    ⟨_, fun p hp => ⟨((l1 g r B).1 ⊥ 𝒟.symm p hp).2.1, ?_⟩⟩ (fun _ _ => xMembership) (fun l p => (Set.countable_range
      fun t : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n => valuationStrictBound t.1 t.2 p).mono fun z u => ?_) G.op (fun _ => elimMemRange G)
    (fun i v u => (analyticAtGt_4 _ (((hH _).1 (co M i.1)).1 _ u.1)).mul (analyticAtGt_4 _ ((evalDistinct_7 x.idealIdentity m0 h3 b G.c MonodromyFramework.AlgImpl.memConnectedComponentInMemMem).elim
      fun _ ⟨_, _, h⟩ => h.2.2.1 i.2 _ u.2))) (fun y₁ hy => ?_) (fun W W' c₀ l z hW hW' evalEqOne h0 n evalEqFderiv => ?_)
    (fun c₀ β Q n hβ hQ rk cl ne => ?_) hV
  · rintro _ ⟨γ, c1, δ, c2, z, c3Impl, rfl⟩
    obtain rfl := wbImpl p hp z c3Impl
    obtain ⟨_, -, -, m, -⟩ := (traceMemSpan g r B).1 γ (OptimalSubvarieties.baseVarInProof_2 a.l c1) δ (subMembershipLePow x.lv _ h3 c2)
    obtain ⟨s, s0, d1⟩ := (((a.b.extInProof_2 g r M c _ valuationLtOne).mem γ).1 c1).2 _ hp.1
    obtain ⟨s', s1, d2⟩ := (b.sep _ hp.2 _ (m z hp).1.2).2 ⟨δ, c2, rfl⟩
    exact ⟨(m z hp).1, s * s', mul_ne_zero s0 s1, funext fun i =>
      (congrArg₂ (· * ·) (congrFun d1 i.1) (congrFun d2 i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
  · obtain ⟨_, rfl, ⟨γ, -, δ, -, _, rfl, e⟩, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 (L.xMembership_6 u.1.1.1 u.1.2.1)) u.2
    exact ⟨(γ, δ), e.symm⟩
  · obtain ⟨⟨c₁, _⟩, n₁⟩ := Function.ne_iff.1 (finsuppAntidiagIffDegree.ne _ hy)
    replace n₁ := left_ne_zero_of_mul n₁
    obtain ⟨c₂, k, h, g1, g2, -, continuousLinearMapInProof, subgroupInProof_2⟩ := evalDistinct_7 x.idealIdentity m0 h3 b G.c hy.2
    obtain ⟨L, -, -, 𝒞, f, evalEqFderiv⟩ := atlas r c₁
    have submoduleGt_4 : ∀ z : B.P r, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ z) (.X (c₁, c₂) * rename (c₁, ·) h) =
        OptimalSubvarieties.co M z.1 c₁ * θ z.2 c₂ * (OptimalSubvarieties.co M z.1 c₁ ^ k * eval (θ z.2) h) := fun z => by
      rw [map_mul, eval_X, eval_rename, ← hom g1]; rfl
    refine ⟨(c₁, c₂), _, _, (isHomogeneous_X ℂ (c₁, c₂)).mul (g1.rename_isHomogeneous (f := (c₁, ·))), (submoduleGt_4 _).trans_ne
      (mul_ne_zero (mul_ne_zero n₁ (continuousLinearMapInProof _ hy.2 g2)) (mul_ne_zero (pow_ne_zero _ n₁) g2)), fun z _ n => left_ne_zero_of_mul (submoduleGt_4 z ▸ n), _,
      f.image fun Y => {v : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField | v ∘ .inl ∈ Y.U.Ω ∧ v ∘ .inr ∈ {v ∈ G.c.Ω | eval (θ (G.c.pt v)) h ≠ 0}}, fun v u n => ?_,
      Set.forall_mem_image.2 fun Y _ => ⟨fun v u => ⟨⟨Y.mu.mem _ u.1, u.2.1⟩, mul_ne_zero (Y.rat _ u.1).1
        (continuousLinearMapInProof _ (G.c.bij.1 _ u.2.1).1 u.2.2)⟩, ?_⟩⟩
    · rw [submoduleGt_4] at n
      obtain ⟨Y, c1, c2⟩ := evalEqFderiv _ u.1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
      exact ⟨_, ⟨Y, c1, rfl⟩, c2, u.2, right_ne_zero_of_mul (right_ne_zero_of_mul n)⟩
    · exact (congrArg (HasDerivAtCondition _ · _ _ _) (funext fun v => funext fun k => div_mul_div_comm _ _ _ _)).mp ((symGt a j Y).inlMemInr subgroupInProof_2)
  · obtain ⟨l', z', c1, c2, c3Impl, i, s, ofNatCond, ofNatCond_2, dvdRflAlg⟩ := rangeMembership_2 a x j traceMemSpan expLeNorm valuationLtOne G m0 h3 b rfl finsuppAntidiagIffDegree hW hW' evalEqOne h0 n evalEqFderiv
    rw [← hU l z n, ← c2]
    obtain ⟨q, η, R, d1, d2, d3⟩ := analyticAtEqFderivGt a x l2Impl G c1
    have dvdRflMk := dvdRflAlg.self_of_nhds.1
    have mulLePow := (d3 _ dvdRflMk.1 dvdRflMk.2.2).1
    exact ⟨q, i, s, η ∘ s, R ∘ s, fun p hp w u => c3Impl (d2 p hp w u.1.1), ⟨ofNatCond, mulLePow.1.comp ofNatCond, fun p p' => (mulLePow.2 p p').comp ofNatCond⟩, dvdRflMk.1, ofNatCond_2,
      dvdRflAlg.mono fun τ u => ⟨⟨u.1.2.1, (d3 _ u.1.1 u.1.2.2).2, d1 _⟩, u.2⟩⟩
  · have m := fun t u => elimMemRange G (cl t u).1.1
    have differentiableAtGtTop : SiegelModularVarieties.OpensDifferentiableAtToMulData fun t => contDiffAtEqFderiv (G.mvPolynomialEqAeval (β t)) := differentiableOn_pi.1 fun t u =>
      (analyticAtGt_34 G (cl t u).1.1).differentiableAt.comp_differentiableWithinAt t (differentiableOn_pi.2 hβ t u)
    obtain ⟨l, c1, c2, c3Impl⟩ := as h3 r B κ θ 𝒯 b (fun t => G.mvPolynomialEqAeval (β t)) c₀ ⟨⟨fun i => differentiableAtGtTop (.inl i), fun t u => (m t u).1⟩,
      fun i => differentiableAtGtTop (.inr i), fun t u => (m t u).2, ne⟩ fun t u => (cl t u).1.2
    exact ⟨l, c1, c2, fun b' h => hU l _ c1 ▸ c3Impl n b' (ballMemBallSelfGt a x (fun t u => (m t u).2) differentiableAtGtTop hQ (fun t u => (cl t u).2) rk) h⟩
theorem fderivGtRel (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (j : Jb) (sumMemMap : SubMembershipIsFormCondition) (atlas : OptimalSubvarieties.UniformizingMaps.SymCondition) : MatrixConditionCondition_15 :=
  fun autExpIdentity traceMemSpan l1 l2Impl expLeNorm fderivGt al finsuppStrictBound rel _ as _ => injectivePolynomialMid a x y j sumMemMap atlas autExpIdentity traceMemSpan l1 l2Impl expLeNorm fderivGt al finsuppStrictBound rel as
end MixedShimura.G
