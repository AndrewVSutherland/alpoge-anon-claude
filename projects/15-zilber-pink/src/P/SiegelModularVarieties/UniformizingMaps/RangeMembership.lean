import P.SiegelModularVarieties.UniformizingMaps.ElimCompInlInrFderivPi
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.PureShimuraVarieties.ShimuraDatumOperations.FreeAlgebraLePow
import P.SiegelModularVarieties.UniformizingMaps.BijSuperset
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.PEqZero
import P.SiegelModularVarieties.UniformizingMaps.GoodPairIdentity
import P.SiegelModularVarieties.UniformizingMaps.ValuationBoundCanonicalHeights
import P.SiegelModularVarieties.UniformizingMaps.PairIdentityValuationBound
import P.SiegelModularVarieties.UniformizingMaps.IsOpenZeroLocus

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix MvPolynomial Filter Topology Metric PureShimura MixedShimura.A SubmoduleFinAttributeCandData
open SiegelModularVarieties.SequenceOfBlowupsCondition (sym isTranscendenceBasisEqTrdeg PolynomialMvPolynomialCondition_2)
open OptimalSubvarieties.UniformizingMaps (elimCard_4 elimCard_2)
open SiegelModularVarieties.F (totalDegreeEqAeval isHomogeneousIdentity)

theorem elimCard_12 {E d κ : Type} {D : Set E} {a : E → d → ℂ} {θ : E → κ → ℂ} {c : κ} {𝒰 : Finset κ} (m : c ∈ 𝒰)
    (h : ∀ k, PolynomialMvPolynomialCondition_2 D a (totalDegreeEqAeval θ c · k)) (n : ∀ v ∈ D, ∏ k ∈ 𝒰, θ v k ≠ 0) (o) : PolynomialMvPolynomialCondition_2 D a (elimCard_2 θ c 𝒰 · o) := by
  have e : ∀ x, eval (totalDegreeEqAeval θ c x) (∏ k ∈ 𝒰, .X k) = (∏ k ∈ 𝒰, θ x k) / θ x c ^ 𝒰.card := fun x => by simp [totalDegreeEqAeval, Finset.prod_div_distrib]
  obtain ⟨r1, -, -, r2, -⟩ := MonodromyFramework.inlInr_55 _ _ D a
  rcases o with _ | k
  exacts [by simpa only [e, inv_div, elimCard_2, Option.elim] using r2 _ (r1 _ _ (∏ k ∈ 𝒰, .X k) h) fun v u => (e v).trans_ne (div_ne_zero (n v u)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.1 (n v u) c m))), h k]
variable {g r L M : ℕ} {B : SubmoduleFinAttributeCandData g} (G : AddSubmonoidAevalCondition B r L M)
theorem elimMemRange {v} (h : v ∈ G.aMemIntermediateField.X) : G.mvPolynomialEqAeval v ∈ B.X r := ⟨h.1, (G.c.bij.1 _ h.2).1⟩
theorem zIdentity_67 {z} (h : z ∈ B.X r) : ∃ v ∈ G.aMemIntermediateField.X, G.mvPolynomialEqAeval v = z :=
  have e := SiegelModularVarieties.SequenceOfBlowupsCondition.symIdentity_2 h.1.1
  ⟨Sum.elim (isTranscendenceBasisEqTrdeg z.1) (G.c.cd z.2), ⟨(congrArg (· ∈ OptimalSubvarieties.detEqUniv g r) e).mpr h.1, (G.c.bij.2 _ h.2).1⟩, Prod.ext e (G.c.bij.2 _ h.2).2.1⟩
theorem analyticAtGt_34 {v} (h : v ∈ G.aMemIntermediateField.X) : AnalyticAt ℂ (fun v => contDiffAtEqFderiv (G.mvPolynomialEqAeval v)) v :=
  analyticAtGtElim (.pi fun p => SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtGtSym (analyticAtInProof_9 _ v) p.1 p.2) (analyticAtGt_4 (f := fun v => B.D.co B.D.y₀ (G.c.pt v)) _
    (((LinearMap.toContinuousLinearMap G.c.B.mulVecLin).analyticAt _).congr
      (mem_of_superset (G.c.op.1.mem_nhds h.2) fun _ u => (G.c.co u).symm)))
instance {m : Type} [Finite m] : Countable (Matrix m m ℤ) := inferInstanceAs (Countable (m → m → ℤ))
instance {n : ℕ} : Countable (memPts n) := Units.val_injective.countable

theorem rangeMembership_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) (traceMemSpan : BaseVarSubMembershipCondition) (expLeNorm : IsOpenIsConnectedCondition_2) {c hMinpolyIdentityPar} (valuationLtOne : OptimalSubvarieties.ValuationCondition g M c hMinpolyIdentityPar) (G : AddSubmonoidAevalCondition B r M M) {κ : Type} [Fintype κ]
    {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝒯 finiteSet} (hM : 0 < M) (h3 : 3 ∣ M) (hB : B.D.Base M θ 𝒯) {Θ} (hEqInProof_53 : Θ = intermediateFieldIdentity (OptimalSubvarieties.co M) θ) (finsuppAntidiagIffDegree : SiegelModularVarieties.F.ModelInProof (B.X r) Θ finiteSet)
    {W W' c₀ l y} (hW : SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity Θ) W) (hW' : SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity Θ) W') (evalEqOne : ¬ W ⊆ W')
    (h0 : ∀ x ∈ B.X r, x ∉ W' → Θ x c₀ ≠ 0) (inlEqMvPolynomial : SubSubmoduleCondition l y) (evalEqFderiv : W ⊆ fixedFieldMemIcc M (submoduleSubmodule l y)) : ∃ l' y', SubSubmoduleCondition l' y' ∧ minpolyIdentity l' y' = minpolyIdentity l y ∧
      submoduleSubmodule l' y' ⊆ fixedFieldMemIcc M (submoduleSubmodule l y) ∧ ∃ (i : Fin (SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity Θ) W) → _) (s : (Fin (SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity Θ) W) → ℂ) → MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField),
      AnalyticAt ℂ s 0 ∧ G.mvPolynomialEqAeval (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (s τ ∈ G.aMemIntermediateField.X ∧ G.mvPolynomialEqAeval (s τ) ∈ W ∩ submoduleSubmodule l' y') ∧
        ∀ k, totalDegreeEqAeval Θ c₀ (G.mvPolynomialEqAeval (s τ)) (i k) = totalDegreeEqAeval Θ c₀ (G.mvPolynomialEqAeval (s 0)) (i k) + τ k := by
  obtain ⟨y1Impl, hy1, ny⟩ := Set.not_subset.1 evalEqOne
  obtain ⟨𝓕, f1, f2⟩ := hW.1
  have x1 := (f2.le hy1).1
  have n0 := mul_ne_zero_iff.1 (hEqInProof_53 ▸ h0 y1Impl x1 ny :)
  obtain ⟨finiteSet_8, s0, s1⟩ := OptimalSubvarieties.UniformizingMaps.containsSpecialLinearIff ((a.b.extInProof_2 g r M c _ valuationLtOne).off _ x1.1)
  obtain ⟨T, hT, finiteSet_7, s2, s3Impl, s4Impl⟩ := MonodromyFramework.valueEqZero_7 hB.model x1.2 n0.2
  obtain ⟨U₁, ⟨hSubMembershipBound, hAlgebraMapIdentity_63, hx₁⟩, mu, z₁⟩ := (OptimalSubvarieties.UniformizingMaps.pairIdentityValuationBound a.G.f.coeffX a.l.extInProof_10 a.l.extInProof_8 a.l.extInProof_9 a.l.extInProof_3 j.exactsSubmoduleIdentity a.b.extInProof_2 a.b.extInProof_5 OptimalSubvarieties.UniformizingMaps.P.analyticAtAnalyticAtConst
    OptimalSubvarieties.UniformizingMaps.elimMvPolynomial_2 a.valuationBound g r M c _ valuationLtOne).2 _ s0 _ ((s1 _).2 n0.1)
  obtain ⟨a₂, ρ₂, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := matrixEqMul_6 G.c M
  obtain ⟨U₂, smulRe, hMatrixIntegrableGt, hx₂, -, cn, z₂, -⟩ := x.ub B.D G.c M a₂ ρ₂ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ 𝒯 hM hB T hT finiteSet_7 s2 _ s3Impl
  have oneMemPow : ∀ z, z ∈ elimCard_4 (B.X r) Θ (finiteSet_8 ×ˢ finiteSet_7) ↔ z.1 ∈ elimCard_4 (OptimalSubvarieties.detEqUniv g r) (OptimalSubvarieties.co M) finiteSet_8 ∧ z.2 ∈ elimCard_4 B.D.X θ finiteSet_7 := fun z => by
    simp only [elimCard_4, Set.mem_setOf_eq, Finset.prod_ne_zero_iff, hEqInProof_53, intermediateFieldIdentity, Finset.mem_product, mul_ne_zero_iff]
    exact ⟨fun h => ⟨⟨h.1.1, fun k u => (h.2 (k, _) ⟨u, s3Impl⟩).1⟩, h.1.2, fun k u => (h.2 (_, k) ⟨(s1 _).2 n0.1, u⟩).2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun k u => ⟨h.1.2 _ u.1, h.2.2 _ u.2⟩⟩⟩
  obtain ⟨V, powBoundInProof, hx, P₀, -, hP⟩ : ∃ V : MonodromyFramework.IooCarrierCondition G.aMemIntermediateField _, (∀ v, v ∈ V.Ω ↔ v ∈ G.aMemIntermediateField.X ∧ G.mvPolynomialEqAeval v ∈ elimCard_4 (B.X r) Θ (finiteSet_8 ×ˢ finiteSet_7)) ∧
      (∀ v, V.x v = Sum.elim (elimCard_2 (OptimalSubvarieties.co M) c₀.1 finiteSet_8 (G.mvPolynomialEqAeval v).1) (elimCard_2 θ c₀.2 finiteSet_7 (G.mvPolynomialEqAeval v).2)) ∧ ∃ P, MonodromyFramework.IsPrimeMvPolynomialCondition_2 V P := by
    obtain ⟨v, m, rfl⟩ := zIdentity_67 G x1
    have m1 := hAlgebraMapIdentity_63.ge (show v ∘ .inl ∈ _ from ⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩)
    have prodEqMul := hMatrixIntegrableGt.ge (show v ∘ .inr ∈ _ from ⟨m.2, s4Impl⟩)
    exact ⟨inrGtEqMatrix mu hSubMembershipBound integrableGt smulRe, fun v => ⟨fun h => ⟨⟨mu.mem _ h.1, (hMatrixIntegrableGt.le h.2).1⟩, (oneMemPow _).2 ⟨hAlgebraMapIdentity_63.le h.1, (hMatrixIntegrableGt.le h.2).2⟩⟩,
      fun h => ⟨hAlgebraMapIdentity_63.ge ((oneMemPow _).1 h.2).1, hMatrixIntegrableGt.ge ⟨h.1.2, ((oneMemPow _).1 h.2).2⟩⟩⟩, fun v => congrArg₂ Sum.elim (congrFun hx₁ _) (congrFun hx₂ _),
      (z₁ ⟨_, m1⟩).elim fun _ p => (z₂ ⟨_, prodEqMul⟩).elim fun _ q => existsGamIntegrableGt mu hSubMembershipBound integrableGt smulRe p q cn ⟨v, m1, prodEqMul⟩⟩
  clear hSubMembershipBound hAlgebraMapIdentity_63 hx₁ mu z₁ smulRe hMatrixIntegrableGt hx₂ cn z₂ U₁ U₂ integrableGt h₁ h₂
  have e1 : ∀ v, totalDegreeEqAeval Θ c₀ (G.mvPolynomialEqAeval v) = fun k => V.x v (.inl (some k.1)) * V.x v (.inr (some k.2)) := fun v => funext fun k => by
    rw [hx, hEqInProof_53]; exact (div_mul_div_comm _ _ _ _).symm
  let V' : MonodromyFramework.IooCarrierCondition G.aMemIntermediateField (_ ⊕ _) := ⟨V.Γ, V.Ω, fun v => Sum.elim (V.x v) (totalDegreeEqAeval Θ c₀ (G.mvPolynomialEqAeval v)), V.isOpen, V.arrGt_2, fun γ c v m =>
    ⟨(V.intermediateFieldAlgebraicNumbers γ c v m).1, by simp only [e1, (V.intermediateFieldAlgebraicNumbers γ c v m).2]⟩, fun v m => analyticAtGtElim (V.analyticAtGtPolynomial v m) (by
      simp only [e1]; exact AnalyticAt.pi fun k => (analyticAt_pi_iff.1 (V.analyticAtGtPolynomial v m) _).mul (analyticAt_pi_iff.1 (V.analyticAtGtPolynomial v m) _)),
    fun v m => (V.imm v m).elim fun f h => ⟨.inl ∘ f, h⟩, fun K c => (V.proper _ (c.image (continuousLinearMapProj_2 .inl).continuous)).imp fun _ a =>
      ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, rfl⟩⟩⟩
  have m0 : c₀ ∈ finiteSet_8 ×ˢ finiteSet_7 := Finset.mem_product.2 ⟨(s1 _).2 n0.1, s3Impl⟩
  have nz : ∀ v ∈ V.Ω, Θ (G.mvPolynomialEqAeval v) c₀ ≠ 0 := fun v m => Finset.prod_ne_zero_iff.1 ((powBoundInProof v).1 m).2.2 _ m0
  have hW2Impl : ∀ v ∈ V.Ω, V'.x v ∈ zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.mvPolynomialEqAeval v ∈ W})) → G.mvPolynomialEqAeval v ∈ W := fun v m h =>
    f2.ge ⟨((powBoundInProof v).1 m).2.1, fun f u => by
      obtain ⟨k, F, b, -, rfl⟩ := f1 u
      have e : ∀ v, aeval (V'.x v) (rename .inr F) = (Θ (G.mvPolynomialEqAeval v) c₀)⁻¹ ^ k * eval (Θ (G.mvPolynomialEqAeval v)) F := fun v =>
        (PureShimura.G.evalIdentity_48 _ _ F).trans ((congrArg (eval · F) (PureShimura.G.intermediateFieldIdentity_7 _ _ _)).trans (PureShimura.G.hom b _ _))
      exact (mul_eq_zero.1 ((e v).symm.trans (h _ (Set.forall_mem_image.2 fun v' m' => (e v').trans
        (mul_eq_zero_of_right _ ((f2.le m'.2).2 _ u)))))).resolve_left (pow_ne_zero _ (inv_ne_zero (nz v m)))⟩
  have hZImpl : zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.mvPolynomialEqAeval v ∈ W})) ⊆ V'.x '' V.Ω := fun z h => by
    obtain ⟨v, m, e⟩ := hP.le (show z ∘ .inl ∈ _ from fun p u => (aeval_rename _ _ _).symm.trans (h _
      (Set.forall_mem_image.2 fun v' m' => (aeval_rename _ _ _).trans (hP.ge ⟨_, m'.1, rfl⟩ p u))))
    refine ⟨v, m, funext fun o => o.rec (congrFun e) fun k => ?_⟩
    simpa [V', e1, e, sub_eq_zero] using h (.X (.inl (.inl (some k.1))) * .X (.inl (.inr (some k.2))) - .X (.inr k))
      (Set.forall_mem_image.2 fun _ _ => by simp [V', e1])
  obtain ⟨i, t1, t2, R, intermediateFieldFrame, hR⟩ := MonodromyFramework.evalEqZero_106 a.G.f.submoduleMatrix_25 a.G.f.coeffX_3 a.G.f.coeffX_2 MonodromyFramework.fillFillHnorm finsuppAntidiagIffDegree hW hW' m0
    ⟨hy1, (oneMemPow _).2 ⟨⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩, s4Impl⟩⟩ ny
  generalize SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity Θ) W = d at i t1 t2 R intermediateFieldFrame hR ⊢
  have t3Impl : ∀ o, PolynomialMvPolynomialCondition_2 {v ∈ V.Ω | G.mvPolynomialEqAeval v ∈ W} (fun v => totalDegreeEqAeval Θ c₀ (G.mvPolynomialEqAeval v) ∘ i) (V'.x · o) := by
    have t := fun k φ (e : ∀ v ∈ V.Ω, totalDegreeEqAeval Θ c₀ (G.mvPolynomialEqAeval v) k = φ v) => (show PolynomialMvPolynomialCondition_2 {v ∈ V.Ω | G.mvPolynomialEqAeval v ∈ W} (fun v => totalDegreeEqAeval Θ c₀ (G.mvPolynomialEqAeval v) ∘ i) φ from
      (t2 (some k)).imp fun _ h => ⟨h.1, fun v m => e v m.1 ▸ h.2 _ ⟨m.2, ((powBoundInProof v).1 m.1).2⟩⟩)
    simp only [V', hx]
    subst hEqInProof_53
    rintro ((o | o) | k)
    exacts [elimCard_12 (θ := fun v => OptimalSubvarieties.co M (G.mvPolynomialEqAeval v).1) ((s1 _).2 n0.1) (fun k => t (k, c₀.2) _ fun v m =>
      mul_div_mul_right _ _ (right_ne_zero_of_mul (nz v m))) (fun v m => ((oneMemPow _).1 ((powBoundInProof v).1 m.1).2).1.2) o,
      elimCard_12 (θ := fun v => θ (G.mvPolynomialEqAeval v).2) s3Impl (fun k => t (c₀.1, k) _ fun v m => mul_div_mul_left _ _ (left_ne_zero_of_mul (nz v m)))
        (fun v m => ((oneMemPow _).1 ((powBoundInProof v).1 m.1).2).2.2) o, t k _ fun _ _ => rfl]
  obtain ⟨finsuppStrictBound, σ, b⟩ := MonodromyFramework.submoduleEqW_2 MonodromyFramework.fderivGtInlInr MonodromyFramework.hcoordEach_7 MonodromyFramework.hscalarInProof_2 V' hZImpl (.inr ∘ i) (fun R h => t1 R fun z u => by
    obtain ⟨v, m, rfl⟩ := zIdentity_67 G u.2.1
    exact h (V'.x v) fun p q => q _ ⟨v, ⟨(powBoundInProof v).2 ⟨m, u.2⟩, u.1⟩, rfl⟩) fun o => (t3Impl o).imp fun _ h => ⟨h.1, fun z u => by
      obtain ⟨v, m, rfl⟩ := hZImpl u
      exact h.2 v ⟨m, hW2Impl v m u⟩⟩
  obtain ⟨ρ, ackBound_4, b⟩ := Metric.eventually_nhds_iff_ball.1 b
  have b1Impl := fun w u => (powBoundInProof _).1 (b w u).2.1
  have b2Impl := fun w u => hW2Impl _ (b w u).2.1 (b w u).2.2.1
  have tr := fun p : OptimalSubvarieties.subgroupInProof_5 g r M × B.D.subMembership M => ((traceMemSpan g r B).1 p.1 (OptimalSubvarieties.baseVarInProof_2 a.l p.1.2) p.2 (subMembershipLePow x.lv _ h3 p.2.2)).elim
    fun _ h => (h.2.2.2 l).imp fun _ h => h.2.2.2 y inlEqMvPolynomial
  obtain ⟨_, ⟨p, rfl⟩, c⟩ := expLeNorm g r B _ (ball finsuppStrictBound ρ) (fun w => G.mvPolynomialEqAeval (σ w)) (Set.range fun p : OptimalSubvarieties.subgroupInProof_5 g r M × B.D.subMembership M =>
    valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule l y) isOpen_ball ((convex_ball _ _).isConnected ⟨_, mem_ball_self ackBound_4⟩)
    (fun w u => (analyticAtGt_34 G (b1Impl w u).1).comp (b w u).1) (Set.image_subset_iff.2 fun w u => (b1Impl w u).2.1) (Set.countable_range _)
    (Set.forall_mem_range.2 fun p => (tr p).imp fun _ h => ⟨_, h.1, h.2.2.1⟩) ⟨finsuppStrictBound, mem_ball_self ackBound_4, mem_of_superset (ball_mem_nhds _ ackBound_4)
      fun w u => (evalEqFderiv (b2Impl w u)).elim fun γ ⟨c1, δ, c2, z, c3Impl, ofNatCond⟩ => ⟨_, ⟨(⟨γ, c1⟩, ⟨δ, c2⟩), rfl⟩, z, c3Impl, ofNatCond.symm⟩⟩
  obtain ⟨l', c1, -, c2, c3Impl, -⟩ := tr p
  obtain ⟨w, w1Impl, w2Impl⟩ := _root_.mem_closure_iff.1 (PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.mvPolynomialDistinct_7 intermediateFieldFrame finsuppStrictBound) _ isOpen_ball (mem_ball_self ackBound_4)
  refine ⟨l', _, c1, c3Impl, c2.ge.trans (Set.image_subset_iff.2 fun z u => ⟨_, p.1.2, _, p.2.2, z, u, rfl⟩), i, fun τ => σ (w + τ),
    AnalyticAt.comp_of_eq (f := (w + ·)) (b w w1Impl).1 (analyticAt_const.add analyticAt_id) (add_zero w), ?_⟩
  simp only [add_zero]
  exact ⟨fun k => w2Impl ((congrArg (eval · R) (b w w1Impl).2.2.2.symm).trans (hR _ ⟨b2Impl w w1Impl, (b1Impl w w1Impl).2⟩ k)),
    (((continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually (isOpen_ball.mem_nhds w1Impl)).mono fun τ u =>
      ⟨⟨(b1Impl _ u).1, b2Impl _ u, c2.le (c ⟨_, u, rfl⟩)⟩, fun k => (congrFun (b _ u).2.2.2 k).trans
        (congrArg (· + τ k) (congrFun (b w w1Impl).2.2.2 k).symm)⟩⟩
end MixedShimura.G
