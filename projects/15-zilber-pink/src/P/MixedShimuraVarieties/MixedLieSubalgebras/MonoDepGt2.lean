import P.MixedShimuraVarieties.MixedLieSubalgebras.Restrict

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem dimGt (G : DomIntegralIdentityFinFaceData) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : F.ModelInProof X θ 𝒯)
    {T : ℂ → A} (c3Impl : OpensDifferentiableAtToMulData fun t => θ (T t)) {i₀ : κ} (h1 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X ∧ θ (T t) i₀ ≠ 0) : ∃ W,
      F.Subvariety X (F.isHomogeneousIdentity θ) W ∧ T 0 ∈ W ∧ (∀ V, F.ClosedImpl X (F.isHomogeneousIdentity θ) V → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V) → W ⊆ V) ∧
        MvPolynomialMetricCondition (F.dim X (F.isHomogeneousIdentity θ) W) fun t => F.totalDegreeEqAeval θ i₀ (T t) := by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨k1Impl, k2Impl⟩ := G.f.coeffX_3 _ _ _ θ 𝒯 m
  have hW := k1Impl (T '' ball 0 1) (Set.image_subset_iff.2 fun t h => (h1 t h).1) ⟨_, 0, z0, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, P', -, -, rfl⟩ h
    simp only [Set.forall_mem_image] at h ⊢
    exact (analyticOnNhdGtEval c3Impl P).eq_zero_or_eq_zero_of_mul_eq_zero (analyticOnNhdGtEval c3Impl P') h (convex_ball _ _).isPreconnected)
  have w1Impl : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ {τ ∈ X | ∀ f ∈ F.isHomogeneousIdentity θ, (∀ y ∈ T '' ball 0 1, f y = 0) → f τ = 0} :=
    fun t h => ⟨(h1 t h).1, fun f _ h' => h' _ ⟨t, h, rfl⟩⟩
  refine ⟨_, hW, w1Impl 0 z0, ?_, fun j => ?_⟩
  · rintro _ ⟨𝓕, h1, rfl⟩ h τ hτ
    exact ⟨hτ.1, fun f hf => hτ.2 f (h1 hf) (Set.forall_mem_image.2 fun t ht => (h t ht).2 f hf)⟩
  by_contra h
  refine Nat.not_succ_le_self _ ((((G.f.submoduleMatrix_25 _ _ ((k2Impl i₀).1 _ hW ⟨_, w1Impl 0 z0, (h1 0 z0).2⟩).1).1 _).2 ⟨j, fun R hR =>
    by_contra fun h0 => h ⟨R, h0, fun t ht => ?_⟩⟩).trans_eq ((G.f.coeffX_2 _ _ _ θ 𝒯 m).2 _ i₀ hW ⟨_, w1Impl 0 z0, (h1 0 z0).2⟩).symm)
  have := hR _ ⟨_, ⟨w1Impl t ht, (h1 t ht).2⟩, rfl⟩
  rwa [aeval_rename] at this
theorem minpolyIdentityBound_7 (l : submoduleFrame) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {𝔩 : Lie (g + r)} {p : Pt (g + r)} (a1 : SubSubmoduleCondition 𝔩 p) :
    ∃ 𝔥, IntegralIdentityLogCondition 𝔥 p ∧ detNeAlgebraMap g 𝔲 ≤ 𝔥 ∧ 𝔩 ≤ 𝔥 ∧ minpolyIdentity 𝔥 p + minpolyIdentity (𝔩 ⊓ lieInProof_2 𝔲 p) p ≤ minpolyIdentity 𝔩 p + minpolyIdentity (lieInProof_2 𝔲 p) p := by
  obtain ⟨m1, prodEqMul, -⟩ := ((l.extInProof_3 g r).2.2 _ a1.1).2.2.2.2.2 𝔲 hu
  have maxLeMaxRightMap := ((l.extInProof_12 g r _ _ a1).2.2.2.1 _ (m1.inlEqMvPolynomial l)).1
  have modelInProof := fun 𝔨 (h : SubSubmoduleCondition 𝔨 p) => ((l.extInProof_12 g r _ _ prodEqMul).2.2.2.1 _ h).2.2.2.2 (normalizerBound l 𝔲 h.2.1)
  obtain ⟨sizeInProof, modelInProof_3⟩ := modelInProof _ a1
  obtain ⟨lieInProof_5, modelInProof_4⟩ := ((l.extInProof_12 g r _ _ sizeInProof).2.2.2.1 _ (m1.inlEqMvPolynomial l)).2.2.2.2 (sup_le
    ((((l.extInProof_3 g r).2.2 _ a1.1).2.2.2.1 _ sizeInProof.2.1).1 sizeInProof) (le_sup_left.trans (LieSubalgebra.le_normalizer _)))
  have n1 := (modelInProof _ maxLeMaxRightMap).2
  have n2Impl := minpolyIdentityBound (inf_le_inf_left (detNeAlgebraMap g 𝔲) (inf_le_left (a := 𝔩) (b := lieInProof_2 𝔲 p))) p
  have toNNRealSubmodule := minpolyIdentityBound (show detNeAlgebraMap g 𝔲 ⊔ 𝔩 ⊓ lieInProof_2 𝔲 p ≤ (detNeAlgebraMap g 𝔲 ⊔ 𝔩) ⊓ lieInProof_2 𝔲 p from
    le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right)) p
  exact ⟨_, m1.up le_sup_right lieInProof_5.2.1, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, by omega⟩
theorem submoduleSubmoduleMembership (l : submoduleFrame) {T₁ : ℂ → Pt (g + r)} (h : MetricBallCondition_3 T₁) {P : Pt (g + r) → Prop} (hP : ∀ᶠ t in 𝓝 0, P (T₁ t))
    (hn : ∃ t ∈ ball (0 : ℂ) 1, T₁ t ≠ T₁ 0) : ∃ T : ℂ → Pt (g + r), MetricBallCondition_3 T ∧ T₁ 0 = T 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (T t)) ∧
      (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧ (∀ a, MvPolynomialMetricCondition a (existsNeZeroInjective T₁) → MvPolynomialMetricCondition a (existsNeZeroInjective T)) ∧ ∀ 𝔩 p, SubSubmoduleCondition 𝔩 p →
        (∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 p) → ∀ t ∈ ball (0 : ℂ) 1, T₁ t ∈ submoduleSubmodule 𝔩 p := by
  obtain ⟨ρ, r1, r2⟩ := restrictImpl_2 hP
  refine ⟨fun t => T₁ (ρ * t), ⟨preimageDifferentiable h.1 fun t h => (r1 t h).2, fun t a => h.2 _ (r1 t a).2⟩, by simp, fun t a => (r1 t a).1,
    ?_, fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun 𝔩 p a b =>
      submoduleSubmoduleMembership_5 l h a (r2 (T₁ · ∈ submoduleSubmodule 𝔩 p) b)⟩
  by_contra! a
  obtain ⟨t, t1, t2⟩ := hn
  exact t2 ((analyticOnNhdGtBall h).eqOn_of_preconnected_of_eventuallyEq (g := fun _ i j => T₁ 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (r2 (T₁ · = T₁ 0) (by simpa using a)) t1)
theorem valueNeZero_13 {κ : Type} {f : ℂ → κ → ℂ} (h : OpensDifferentiableAtToMulData f) {i : κ} (h0 : f 0 i ≠ 0) : ∀ᶠ t in 𝓝 0, f t i ≠ 0 :=
  (analyticOnNhdBall_2 h i 0 (mem_ball_self one_pos)).continuousAt.eventually_ne h0
end N
open N

theorem monoDepGt_11 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (a : subalgebraInProof_13) : SubringClosedCondition_3 := fun g =>
    PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (b.extInProof_13 g) (b.conjInProof_13 g)) (a.conjInProof_26 g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO hZImpl hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.extInProof_2 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.evalIffFilter hO.1)
  have c1 := compOfEqDifferentiableAtGt b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := submoduleSubmoduleMembership l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ optionEquivLeftEqZero D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, optionEquivLeftEqZero Z.β (co M p) i ≠ 0 ∧ optionEquivLeftEqZero Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((valueNeZero_13 c1 hc).and (valueNeZero_13 (evalMonomialMonomialGt c1 D.α) hi)).and
      ((eventually_all.2 fun i => (valueNeZero_13 (evalMonomialMonomialGt c1 Z.β) (hO.2 i).1).and (valueNeZero_13 (evalMonomialMonomialGt c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) hZImpl))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := compOfEqDifferentiableAtGt b hT M
  have c3Impl : OpensDifferentiableAtToMulData fun t => D.θ (T t) := evalMonomialMonomialGt c2 D.α
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := dimGt G (θ := D.θ) D.model c3Impl fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have ofNatCond : OpensDifferentiableAtToMulData fun t => F.totalDegreeEqAeval D.θ i₀ (T t) := fun i => (c3Impl i).fun_div (c3Impl i₀) fun t h => (h1 t h).1.2
  have ofNatCond_2 : OpensDifferentiableAtToMulData fun t => F.totalDegreeEqAeval (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have hValuationEqMax := (G.f.conjInProof_17 _ _ _ _ _ ofNatCond ofNatCond_2 submoduleInProof_20).2 fun j => ballEqZero k ofNatCond (f := fun t => F.totalDegreeEqAeval (co M) (none, c₀) (T t) j)
    (fun _ => ofNatCond_2 j) fun t ht => isAlgebraicGt_2 (x := D.θ (T t)) (h1 t ht).1.2
      (((b.conjInProof_11 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have ackBound_2 := a3 (0 + minpolyIdentity 𝔩 (T 0)) _ (finrankInProof_4 G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => evalRenameRenameMem l h a1 a2) hValuationEqMax
  have a4Impl := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) hValuationEqMax
  obtain ⟨𝔥, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := minpolyIdentityBound_7 l D.symm a1
  have addLePow := (ha r 𝔲 D).2 _ _ n1 n2Impl
  have mulLePow_4 := distLeAdd.aevalIdentityEqMinpolyIdentity l (ha r 𝔲 D) a1.1
  have coreInProof_4 : D.subMembershipSubalgebra _ := ⟨_, _, n1, n2Impl, rfl⟩
  refine ⟨W, w1Impl, w2Impl, submoduleExpSym V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.submoduleMatrixNoethLe G (((ha r 𝔲 D).1.least τ
    (wSubsetX_2 w1Impl.1 hτ)).2 ⟨coreInProof_4, submoduleExpSym _ ((ha r 𝔲 D).1.sub _ coreInProof_4).1.1 (fun t h => xMembership _ (submoduleSubmoduleInclusion toNNRealSubmodule _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [distLeAdd.zilberPinkConjectureEqToL, distLeAdd.isHomogeneousIdentity] at addLePow mulLePow_4 ⊢
  omega
end OptimalSubvarieties
