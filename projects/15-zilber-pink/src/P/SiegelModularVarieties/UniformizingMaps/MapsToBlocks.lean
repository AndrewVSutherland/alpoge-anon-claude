import P.PureShimuraVarieties.ShimuraDatumOperations.FromBlocksFromBlocksApply
import P.SiegelModularVarieties.UniformizingMaps.MaxIdentityConn

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura PureShimura.L Filter Topology Metric SubmoduleFinAttributeCandData Module
open SiegelModularVarieties (idealMvPowerSeries_2 Pt)
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34 sym isTranscendenceBasisEqTrdeg AnalyticOnNhdMatrixCondition matrixInProof_35 subringIdentity IsOpenConvConvexAnalyticOnNhdData subInProof_4 MvPolynomialEvalCondition_13 SubmoduleSubmonoidMatrixCondition_5 matrixIdentity_78 matrixIdentity_84 matrixEqZero_21 cardLeR)
open OptimalSubvarieties.UniformizingMaps (SubmoduleCondition_10)

theorem denseInProof_3 {d n : Type} [Fintype d] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ} {a Δ D} (constantCoeffEqAlgebraMap : IsOpenConvConvexAnalyticOnNhdData a Δ D) (analyticAtGtPolynomial : AnalyticOnNhdMatrixCondition ℂ c D)
    (one : ∀ u ∈ Δ, c (a u) = 1) {lamSubmodule} (hu₂ : lamSubmodule ∈ Δ) : SubmoduleCondition_10 c (a lamSubmodule) := by
  rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ hkerImpl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
  have addBoundCls := (constantCoeffEqAlgebraMap.analyticAtGtPolynomial lamSubmodule hu₂).continuousAt.tendsto
  have h1 : ∀ᶠ u in 𝓝 lamSubmodule, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
    filter_upwards [constantCoeffEqAlgebraMap.isOpen.mem_nhds hu₂, addBoundCls.eventually hkerImpl, addBoundCls.eventually hψ.eventually_analyticAt] with u hu hk hIsUnitEqMatrix
    have hau := (constantCoeffEqAlgebraMap.analyticAtGtPolynomial u hu).differentiableAt
    refine ⟨hIsUnitEqMatrix.differentiableAt.comp u hau, ?_⟩
    rw [fderiv_fun_comp u hIsUnitEqMatrix.differentiableAt hau]
    ext1
    refine hk (fderiv ℂ a u 1) ?_
    rw [← matrixIdentity_78 (fun i j => (analyticAtGtPolynomial i j _ (constantCoeffEqAlgebraMap.maps hu)).differentiableAt) hau,
      matrixIdentity_84 (Filter.mem_of_superset (constantCoeffEqAlgebraMap.isOpen.mem_nhds hu) one), matrixEqZero_21]
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ᶠ u in 𝓝 lamSubmodule, ψ (a u) - ψ (a lamSubmodule) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
    sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
      (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
  have h4 := (MonodromyFramework.submoduleMatrix_97 _).1 (ball (a lamSubmodule) ε) (fun w => ψ w - ψ (a lamSubmodule)) a lamSubmodule isOpen_ball (convex_ball _ _).isPreconnected
    (fun w hw => (hb w hw).1.sub analyticAt_const)
    ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a lamSubmodule)))), Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
      simpa [subInProof_4, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
    (constantCoeffEqAlgebraMap.ind lamSubmodule hu₂) ((addBoundCls.eventually (ball_mem_nhds _ hε)).and h3)
  exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)

theorem finrankIdentity {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (p : V →ₗ[ℂ] V₁) (i : V₂ →ₗ[ℂ] V) (h : Function.Injective i) (z : ∀ x, p (i x) = 0) (E : Submodule ℂ V) :
    finrank ℂ (E.map p) + finrank ℂ (E.comap i) ≤ finrank ℂ E := by
  rw [← (p.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective (f := (i.submoduleComap E).codRestrict _ fun x => z x)
    fun x y e => Subtype.ext (h (congrArg (·.1.1) e))) _
section
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
def matrixInProof_484 : (Matrix p p ℂ × Matrix q q ℂ) →ₗ[ℂ] Matrix (p ⊕ q) (p ⊕ q) ℂ := ⟨⟨fun b => fromBlocks b.1 0 0 b.2,
  fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
end

variable {g r L M : ℕ} {B : SubmoduleFinAttributeCandData g} {G : AddSubmonoidAevalCondition B r L M}
theorem fromBlocksIdentity_16 (v : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField) (b₁ b₂) : MonodromyFramework.ev v (fromBlocks b₁ 0 0 b₂) = fromBlocks (fromBlocks 0 (SiegelModularVarieties.SequenceOfBlowupsCondition.ev (sym (v ∘ .inl)) b₁) 0 0) 0 0
    ((1 - B.D.natDegreeNeEval_2 B.D.y₀) * B.D.e2 (-(G.c.B *ᵥ v ∘ .inr)) * b₂ * (B.D.e2 (G.c.B *ᵥ v ∘ .inr) * B.D.natDegreeNeEval_2 B.D.y₀)) := by
  change (1 - fromBlocks _ 0 0 _) * G.matrixInProof_24.map _ * _ * G.TotalDegreeValuationSubringCondition.map _ * fromBlocks _ 0 0 _ = _
  rw [(G.hT v).1, (G.hT v).2, fromBlocksIdentity_5, fromBlocksIdentity_5, fromBlocksIdentity_2, fromBlocksIdentity_2, fromBlocksIdentity_2, fromBlocksIdentity_2, mul_assoc _ (B.D.e2 _) (B.D.natDegreeNeEval_2 _), SiegelModularVarieties.SequenceOfBlowupsCondition.ev,
    ← fromBlocks_toBlocks b₁]
  simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem top (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) (en : OptimalSubvarieties.UniformizingMaps.SubfieldAddSubmonoidCondition) (logLeMul : SubgroupZModMinpolyIdentityCondition) {M' c₀} (Y : OptimalSubvarieties.UniformizingMaps.MatrixIsOpenConvexIsConnectedData g r M' L c₀) {m d1 d2 : Type} [Fintype m]
    [Fintype d1] [Fintype d2] {U : MonodromyFramework.IooCarrierCondition G.aMemIntermediateField (Fin Y.n ⊕ m)} {v₁} {C : MonodromyFramework.submonoidMatrix U v₁} {α ρ} {β : ℂ → d1 ⊕ d2 → ℂ} (hP : MonodromyFramework.submoduleInProof_22 C α ρ β)
    (hU : ∀ v ∈ U.Ω, v ∘ .inl ∈ Y.U.Ω ∧ U.x v ∘ .inl = Y.U.x (v ∘ .inl))
    (hG : ∀ v ∈ C.W, ∃ Z, C.G v = fromBlocks (Y.C.subgroupInProof_15 (v ∘ .inl)) 0 0 Z) : ∃ u ∈ ball 0 ρ, ∃ l, SubSubmoduleCondition l (G.mvPolynomialEqAeval (α u)) ∧
      (∀ᶠ t in 𝓝 u, G.mvPolynomialEqAeval (α t) ∈ submoduleSubmodule l (G.mvPolynomialEqAeval (α u))) ∧ minpolyIdentity l (G.mvPolynomialEqAeval (α u)) + 1 ≤ Fintype.card d1 := by
  classical
  obtain ⟨R⟩ := MonodromyFramework.matrixElimDenSym _ _ _ _ U _ C _ _ β hP
  obtain ⟨X⟩ := MonodromyFramework.memSubmoduleHcoordEach _ _ _ _ U _ C _ _ β hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, evalEqFderiv, cn, -, sec, hSecLie, lie, matrixEqExp, hE, logHeightLeFinrank⟩ := MonodromyFramework.elimConditionElimCondition _ _ _ _ U _ C _ _ β hP X
  obtain ⟨can, det, one, -⟩ := MonodromyFramework.inlInrSubmoduleMatrix _ _ _ _ U _ C _ _ β X
  have finsuppStrictBound := X.constantCoeffEqAlgebraMap.maps hu
  choose! Z hZImpl using hG
  have off : ∀ i k, (∀ A A', fromBlocks A 0 0 A' i k = (0 : ℂ)) → ∀ w ∈ X.D, X.idealIdentity w i k = 0 := fun i k e =>
    (MonodromyFramework.submoduleMatrix_97 _).1 _ _ β u X.constantCoeffEqAlgebraMap.isOpenInProof X.constantCoeffEqAlgebraMap.conv.isPreconnected (X.measureInProof_7 i k) ⟨X.Q.P (.inr (i, k)), fun z => X.Q.ne
      (zero_dvd_iff.1 (by simpa [z] using X.Q.lc (.inr (i, k)))), fun w hw => (X.aevalNeEval w hw).2 (.inr (i, k))⟩ (X.constantCoeffEqAlgebraMap.ind u hu)
      (mem_of_superset (X.constantCoeffEqAlgebraMap.isOpen.mem_nhds hu) fun t ht => ⟨X.constantCoeffEqAlgebraMap.maps ht, by
        rw [(X.val t ht).2.2, hZImpl _ (hP.mem (X.sub ht)), e]⟩)
  have gb : ∀ w ∈ X.D, X.idealIdentity w = fromBlocks (X.idealIdentity w).toBlocks₁₁ 0 0 (X.idealIdentity w).toBlocks₂₂ := fun w hw => by
    ext (i | i) (k | k)
    exacts [rfl, off _ _ (fun _ _ => rfl) w hw, off _ _ (fun _ _ => rfl) w hw, rfl]
  set c₁ := fun w => 1 * (X.idealIdentity w).toBlocks₁₁ * (Y.C.subgroupInProof_15 (X.s w ∘ .inl))⁻¹
  set c₂ := fun w => (X.idealIdentity w).toBlocks₂₂ * (Z (X.s w))⁻¹
  have cbImpl : ∀ w ∈ X.D, X.c w = fromBlocks (c₁ w) 0 0 (c₂ w) := fun w hw => by
    have m := (X.eventuallyAllMemMem w hw).1
    rw [MonodromyFramework.EtaleCoordinates.c, hZImpl _ m, fromBlocksIdentity_10 (hZImpl _ m ▸ (det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ m).1))
      (C.ne _ m).2)), gb w hw, fromBlocksIdentity_2, ← one_mul (toBlocks₁₁ _)]
  have rangeLeStar : ∀ w ∈ X.D, ∀ i, subringIdentity X.c i w = matrixInProof_484 (subringIdentity c₁ i w, subringIdentity c₂ i w) := fun w hw i => by
    rw [subringIdentity, matrixIdentity_84 (mem_of_superset (X.constantCoeffEqAlgebraMap.isOpenInProof.mem_nhds hw) cbImpl), matrixEqFromBlocks_2, cbImpl w hw, fromBlocksIdentity_10 (cbImpl w hw ▸ det w hw), fromBlocksIdentity_2]
    rfl
  obtain ⟨𝔨, rfl, k2Impl⟩ : ∃ 𝔨, 𝔥 = Submodule.map matrixInProof_484 𝔨 ∧ Submodule.span ℂ (Set.range fun i => subringIdentity c₁ i (β u)) = 𝔨.map (.fst ℂ _ _) :=
    ⟨Submodule.span ℂ (Set.range fun i => (subringIdentity c₁ i (β u), subringIdentity c₂ i (β u))), by
      simp only [hSecLie, rangeLeStar _ finsuppStrictBound, Submodule.map_span, ← Set.range_comp]; exact ⟨rfl, rfl⟩⟩
  have k3 : ∀ b, matrixInProof_484 b ∈ 𝔨.map matrixInProof_484 → b.1 ∈ 𝔨.map (.fst ℂ _ _) := fun b ⟨b', h1, h2⟩ => ⟨b', h1, (fromBlocks_inj.1 h2).1⟩
  obtain ⟨S₁, Γ₁, 𝔩, 𝔫, -, mon, hMonInl, md₁⟩ := en g r _ _ Y.U _ Y.C ⟨fun i => X.Q.P (Sum.map .inl (Prod.map .inl .inl) i), X.Q.h, X.Q.ne,
    fun _ => X.Q.lc _, fun _ => X.Q.sep _⟩ X.D (β u) (fun w => X.s w ∘ .inl) (fun w => (X.idealIdentity w).toBlocks₁₁) 1 Y.mu Y.full
    ⟨⟨X.constantCoeffEqAlgebraMap.isOpenInProof, X.constantCoeffEqAlgebraMap.conv, finsuppStrictBound⟩, ⟨fun w hw => (analyticAtInProof_9 _ _).comp (X.qDvdAeval w hw), fun i k => X.measureInProof_7 _ _⟩, fun w hw =>
      ⟨⟨(X.aevalNeEval w hw).1, (hU _ (C.sub (X.eventuallyAllMemMem w hw).1)).1, fun i => by
        have := (X.aevalNeEval w hw).2 (Sum.map .inl (Prod.map .inl .inl) i)
        rw [← (MonodromyFramework.powBoundInlInr_2 _ _ _ _ U _ C _ _ β hP X w hw).1] at this
        rw [← (hU _ (C.sub (X.eventuallyAllMemMem w hw).1)).2]
        cases i <;> exact this⟩, left_ne_zero_of_mul ((det_fromBlocks_zero₂₁ _ _ _).symm.trans_ne (gb w hw ▸ (X.eventuallyAllMemMem w hw).2.1))⟩, by
      rw [one_mul, (X.val u hu).2.2, hZImpl _ (hP.mem (X.sub hu)), X.valuationBound_9 u hu]; rfl⟩
    (denseInProof_3 X.constantCoeffEqAlgebraMap (fun i k => (can (.inl i) (.inl k)).congr X.constantCoeffEqAlgebraMap.isOpenInProof fun w hw => congrFun (congrFun (cbImpl w hw) (.inl i)) (.inl k))
      (fun t ht => (fromBlocks_inj.1 ((cbImpl _ (X.constantCoeffEqAlgebraMap.maps ht)).symm.trans ((one t ht).trans fromBlocks_one.symm))).1) hu)
    (k2Impl ▸ by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      refine k3 (b * b' - b' * b) ?_
      rw [map_sub, show matrixInProof_484 (b * b') = matrixInProof_484 b * matrixInProof_484 b' from (fromBlocksIdentity_2 _ _ _ _).symm,
        show matrixInProof_484 (b' * b) = matrixInProof_484 b' * matrixInProof_484 b from (fromBlocksIdentity_2 _ _ _ _).symm]
      exact lie _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩) fun w hw i => k2Impl.ge (k3 _ (rangeLeStar w hw i ▸ (sec w hw).2 i))
  obtain ⟨V, v1, v2⟩ := fromBlocksMembership a x j G evalEqFderiv cn lie matrixEqExp fun _ ⟨b, _, e⟩ => ⟨_, _, e.symm⟩
  have s1 : ∀ t ∈ X.Δ, (G.mvPolynomialEqAeval (α t)).1 ∈ (fun p => sym p.2.1) '' S₁ := fun t ht =>
    ⟨_, hMonInl _ (X.constantCoeffEqAlgebraMap.maps ht), congrArg (fun v => sym (v ∘ Sum.inl)) (X.valuationBound_9 t ht)⟩
  obtain ⟨n1, n2Impl, -⟩ := mon.inlEqMvPolynomial _ (s1 u hu)
  obtain ⟨toNNRealSubmodule, powBoundInProof_3⟩ := v1 _ (sec _ finsuppStrictBound).1
  simp only [X.valuationBound_9 u hu] at toNNRealSubmodule powBoundInProof_3 md₁
  let ι : MatrixMvPolynomialCondition B.D.n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition B.E.n ℚ := LinearMap.funLeft ℚ ℚ B.e.symm ∘ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ).symm.toLinearMap ∘ₗ .inr _ _ _
  obtain ⟨p1, p2⟩ := logLeMul g r B (𝔩, V) _ (V.comap ι) ⟨n1, toNNRealSubmodule⟩ fun _ => Iff.rfl
  obtain ⟨k, p3Impl, primrecGtPair, primrecGt⟩ := (x.dimInProof_2 _ _ _).1 p1
  have mulVecAddMulVecSmul := ((x.dimInProof_3 _ _ _ p1).2.1 k primrecGtPair.1 primrecGt.ge).1
  refine ⟨u, X.sub hu, (𝔩, V), ⟨n1, toNNRealSubmodule⟩, mem_of_superset (X.constantCoeffEqAlgebraMap.isOpen.mem_nhds hu) fun t ht =>
    ⟨n2Impl (s1 t ht), X.valuationBound_9 t ht ▸ powBoundInProof_3 _ (sec _ (X.constantCoeffEqAlgebraMap.maps ht)).1⟩, ?_⟩
  let π : MonodromyFramework.matrixSymplecticGroup G.aMemIntermediateField ℂ →ₗ[ℂ] Pt (g + r) := ⟨⟨fun b => b.toBlocks₁₁.toBlocks₁₂, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have q0 := finrankIdentity π (matrixInProof_484 ∘ₗ .inr ℂ _ _) (fun _ _ e => (fromBlocks_inj.1 e).2.2.2) (fun _ => rfl) E
  have q1Impl := md₁ (E.map π) fun _ h => (k2Impl.le h).elim fun b hb => ⟨_, logHeightLeFinrank _ ⟨b, hb.1, rfl⟩, hb.2 ▸ congrArg π (fromBlocksIdentity_16 _ b.1 b.2)⟩
  obtain ⟨y1Impl, y2⟩ := G.c.bij.1 _ (U.arrGt_2 1 (one_mem _) _ (C.sub (hP.mem (X.sub hu)))).2
  obtain ⟨a1, -, -, -, -, -, a2⟩ := x.hc _ B.D.L _ B.D.mem
  obtain ⟨b, b1Impl, b2Impl⟩ := a1.surjOn y1Impl
  obtain ⟨b3Impl, b4Impl⟩ := (x.coe B.D _ (mem_connectedComponentIn B.D.mem)).2.2 b b1Impl
  have pointSubmoduleLePow := (G.c.bij.2 _ y1Impl).2.2
  rw [b2Impl] at b3Impl b4Impl
  rw [y2, b3Impl] at pointSubmoduleLePow
  have q2Impl := MonodromyFramework.IsLeastCondition.minpolyIdentityLeFinrank B.D k (G.mvPolynomialEqAeval (α u)).2 _ _ (E.comap (matrixInProof_484 ∘ₗ .inr ℂ _ _)) (fun z hz => by
    have := logHeightLeFinrank _ (v2 k ((x.dimInProof_2 _ _ _).2 primrecGtPair).2.1 p3Impl z hz)
    rwa [fromBlocksIdentity_16, SiegelModularVarieties.SequenceOfBlowupsCondition.ev, Matrix.mul_zero, Matrix.zero_mul, fromBlocks_zero] at this) fun z hz h0 =>
      MonodromyFramework.IsLeastCondition.gEqZero_2 B.D (pointSubmoduleLePow ▸ (a2 b b1Impl).1.2) (pointSubmoduleLePow ▸ b4Impl) (MonodromyFramework.AlgImpl.mulEqOne_11 B.D.mem (by
        rw [← G.c.op.2.2.2.2, ← mulVec_mulVec]; exact MonodromyFramework.AlgImpl.mulVecSmulMulVecSubEq B.D.mem _)) hz ((mul_assoc _ _ _).trans h0)
  exact (Nat.succ_le_succ (p2.trans ((add_le_add q1Impl (mulVecAddMulVecSmul.trans q2Impl)).trans q0))).trans hE

theorem infinitePlaceInProof_16 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) (atlas : OptimalSubvarieties.UniformizingMaps.SymCondition) (en : OptimalSubvarieties.UniformizingMaps.SubfieldAddSubmonoidCondition) (l1 : LieMinpolyIdentityCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (logLeMul : SubgroupZModMinpolyIdentityCondition) (fullGam : BaseSubmonoidMatrixCondition) : BaseMetricCondition := by
  classical
  intro g
  obtain ⟨M₀, hM0Impl, subMembership⟩ := atlas g
  refine ⟨M₀, hM0Impl, fun M hM hd h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨hPowApply_4, m₁⟩, hPowApply_2, m₂, t₁, ht₁, ne⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, evalEqFderiv⟩ := subMembership M hM hd r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have subIsSymm : ∀ t ∈ ball (0 : ℂ) 1, sym (isTranscendenceBasisEqTrdeg (z t).1) = (z t).1 := fun t ht => SiegelModularVarieties.SequenceOfBlowupsCondition.symIdentity_2 (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := evalEqFderiv (isTranscendenceBasisEqTrdeg (z 0).1) ((congrArg (· ∈ OptimalSubvarieties.detEqUniv g r) (subIsSymm 0 hz)).mpr (m₁ 0 hz))
    ((subIsSymm 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := fullGam g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have bjImpl := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField := fun t => Sum.elim (isTranscendenceBasisEqTrdeg (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.mvPolynomialEqAeval (α t) = z t := fun t ht => Prod.ext (subIsSymm t ht) (bjImpl t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((SiegelModularVarieties.SequenceOfBlowupsCondition.symEqV _).symm.trans (congrArg (isTranscendenceBasisEqTrdeg ·.1) e₁))
    ((G.c.bij.1 _ (U.arrGt_2 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (contDiffAtEqFderiv (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := contDiffAtEqFderiv (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, contDiffAtEqFderiv, Sum.elim_inr, ← (bjImpl t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have differentiableAtGtTop : SiegelModularVarieties.OpensDifferentiableAtToMulData fun t => contDiffAtEqFderiv (z t) := fun p => p.rec hPowApply_4 hPowApply_2
  have analyticAtGtPolynomial := fun p => (differentiableAtGtTop p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (analyticAtGtPolynomial · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := MonodromyFramework.submoduleMatrixElimCondition _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.mvPolynomialEqAeval
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have constantCoeffEqAdd : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, n2Impl, toNNRealSubmodule⟩ := top a x j en logLeMul Y (ρ := min ρ 1) ⟨p0, hP.analyticOnNhdBall.mono constantCoeffEqAdd, hP.mem.mono_left constantCoeffEqAdd, hP.prodLeNorm.mono constantCoeffEqAdd, fun Q h =>
    (MonodromyFramework.submoduleMatrix_97 _).2 _ β (convex_ball _ _).isPreconnected hP.prodLeNorm hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.hBallGtInl p).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩,
    fun p => (hP.coeffNeEval p).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩,
    fun i j => (hP.hBallGt i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, powBoundInProof_3⟩ := expLeNorm g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {submoduleSubmodule l (G.mvPolynomialEqAeval (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (analyticAtGtPolynomial · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (n2Impl.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨k1Impl, k2Impl, k3, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (powBoundInProof_3 ⟨0, hz, rfl⟩)
  refine ⟨l, k1Impl, fun t ht => k2Impl.ge (powBoundInProof_3 ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = SiegelModularVarieties.F.totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ (G.mvPolynomialEqAeval v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have algebraicIndependentNeZero : MvPolynomialEvalCondition_13 0 fun u (i : s) => Sum.elim (α u) (fun p => SiegelModularVarieties.F.totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := cardLeR s _ algebraicIndependentNeZero (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.conjInProof_17 _ _ a' _ α differentiableAtGtTop (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := cardLeR s _ algebraicIndependentNeZero (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at toNNRealSubmodule
  omega

theorem subringCore (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) : SubmoduleConditionUniformBounds_2 := fun atlas en _ _ _ _ l1 expLeNorm logLeMul fullGam _ => infinitePlaceInProof_16 a x j atlas en l1 expLeNorm logLeMul fullGam
end MixedShimura.A
