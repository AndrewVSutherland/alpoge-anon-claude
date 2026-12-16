import P.MixedShimuraVarieties.MixedCaseAssembly.MatrixRadicalDecreasingBy

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Module Matrix Metric Filter Topology
open OptimalSubvarieties (PrimesPminLogPminData.mono PrimesPminLogPminData.depGt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}

open OptimalSubvarieties SiegelModularVarieties Complex in
theorem submoduleSubmoduleMembership_4 (a : SubmoduleFrameSubalgebraEmbGraphData) (hu : ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {𝔥 : SiegelModularVarieties.Lie (g + r)} {T₀ : Pt (g + r)} (h : OptimalSubvarieties.SubSubmoduleCondition 𝔥 T₀) : OptimalSubvarieties.SubSubmoduleCondition (detNeAlgebraMap g 𝔲 ⊔ 𝔥) T₀ ∧
    ∀ T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲 ⊔ 𝔥) T₀, ∃ T' ∈ OptimalSubvarieties.submoduleSubmodule 𝔥 T₀, T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T' := by
  have l := a.l
  obtain ⟨a1, -, a3, -⟩ := l.extInProof_7 g r
  have nm := normalizerBound l 𝔲 h.2.1
  refine ⟨(((l.extInProof_12 g r _ _ (((l.extInProof_3 g r).2.2 _ h.1).2.2.2.2.2 𝔲 hu).2.1).2.2.2.1 _ h).2.2.2.2 nm).1, fun T w => ?_⟩
  have hT := w.1
  obtain ⟨lieInProof_140, e⟩ : ∃ lieInProof_140 : SiegelModularVarieties.Lie (g + r), lieInProof_140.toSubmodule = (detNeAlgebraMap g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((detNeAlgebraMap g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : detNeAlgebraMap g 𝔲 ⊔ 𝔥 ≤ lieInProof_140 := sup_le (fun _ h => e.ge (Submodule.mem_sup_left h)) fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨Y, y1Impl, Y', y2, hRLeY⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := OptimalSubvarieties.integralBound (detNeAlgebraMap g 𝔲) ⊔ OptimalSubvarieties.integralBound 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show OptimalSubvarieties.toC (a + b) = OptimalSubvarieties.toC a + OptimalSubvarieties.toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) (integralBoundBound_2 l1 w.2))
  have z : ∀ t (S S' : subalgebraInProof_3 r ℂ), analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) S + t • analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) S' = analyticAtIdentity 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, b1Impl, rfl⟩ : ∃ S : subalgebraInProof_3 r ℂ, S.IsSymm ∧ Y = analyticAtIdentity 0 0 0 S := by
    clear hRLeY
    induction y1Impl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
        simp [OptimalSubvarieties.toC, analyticAtIdentity, detEqFromCols]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (l.extInProof_8 g r).2.1 _ hT.2 (morGt T) _ (((l.extInProof_8 g r).1 T hT).2.1.add (b1Impl.smul (I / 2)))
  have ofNatCond_2 := (l.extInProof_9 g r _ c1).2.2.1
  rw [c2, c3Impl, ofNatCond, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at ofNatCond_2
  have dvdRflAlg := ofNatCond_2.trans (Eq.trans (by simp [rankLeMinpoly]) ((congrArg (· + (-1 : ℂ) • analyticAtIdentity 0 0 0 S) (l.extInProof_9 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [dvdRflAlg, add_sub_right_comm, ← hRLeY]; simpa using y2⟩, hT, by rw [dvdRflAlg]; simpa using y1Impl⟩

theorem existsNumberField_2 (x : B.P r) : B.filterInProof_4 x ∘ (B.e ∘ .inr) = x.2 := funext fun i => inrIdentity_3 i
theorem submoduleSubmoduleIff_5 {𝔩 : SiegelModularVarieties.Lie (g + r)} {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ submoduleSubmodule (𝔩, bkImpl (B.e ∘ .inr) ⊥) x ↔ z.1 ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have e : (B.filterInProof_4 z - B.filterInProof_4 x) ∘ (B.e ∘ .inr) = z.2 - x.2 := by rw [← existsNumberField_2 z, ← existsNumberField_2 x]; rfl
  refine ⟨fun u => ?_, fun u => ⟨filterMembership ⟨w.1, u ▸ h.2⟩, submoduleIff_17.2 (by rw [e, u, sub_self]; exact zero_mem _)⟩⟩
  have := submoduleIff_17.1 u.2
  rw [e] at this
  exact sub_eq_zero.1 (xEqZero_3.le this)

theorem monoDepGt_7 (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (sumMemMap : SubMembershipIsFormCondition) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (logLeMul : SubgroupZModMinpolyIdentityCondition) (fderivGt : InfinitePlaceModelCondition) (finsuppAntidiagIffDegree : ModelSubmoduleSubmoduleCondition) (al : MatrixOptCondition) : InfinitePlaceClosedCondition_2 := by
  intro g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (fderivGt g) (al g)) (PrimesPminLogPminData.depGt (finsuppAntidiagIffDegree g) (aevalEqZero_6 a sumMemMap fderivGt al g)))
    (PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (a.a.conjInProof_26 g))) ?_
  rintro M M0 ⟨⟨⟨fderivGt, al⟩, finsuppAntidiagIffDegree, a0⟩, ⟨c, finiteSet, hg⟩, as⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV ⟨_, y⟩ pV matrixCons T₁ hT₁ rfl h1 h2 t₀ t1
  obtain ⟨⟨finiteSet_3, m₀⟩, fderivGt, -⟩ := fderivGt r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have sep := (finsuppAntidiagIffDegree r 𝔲 𝒟 h3 B κ θ 𝒯 b).2
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine by_contra fun t2 => matrixCons ?_
  have hp := OptimalSubvarieties.N.wSubsetX_2 hV pV
  obtain ⟨c₀, hc⟩ := ((a.b.extInProof_2 g r M c finiteSet hg).off _ hp.1).2 none
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (b.model.ne _ hp.2)
  replace hj : θ y j₀ ≠ 0 := hj
  obtain ⟨T, hT, e0, r1, r2, addBound, zMod_4⟩ := OptimalSubvarieties.N.submoduleSubmoduleMembership a.l hT₁ (P := fun Z => OptimalSubvarieties.co M Z (none, c₀) ≠ 0 ∧ (Z, y) ∈ V)
    ((OptimalSubvarieties.N.valueNeZero_13 (OptimalSubvarieties.N.compOfEqDifferentiableAtGt a.b hT₁ M) hc).and (eventually_of_mem (ball_mem_nhds _ one_pos) h1))
    ⟨t₀, t1, fun e => t2 (by rw [e]; exact OptimalSubvarieties.yMemSubmoduleSubmodule _ hp.1)⟩
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT r2 fun t h => (r1 t h).1
  obtain ⟨W, w1Impl, -, submoduleExpSym, submoduleInProof_20⟩ := OptimalSubvarieties.N.dimGt a.G m₀ (T := fun t => ((T t, y) : B.P r))
    (fun i => (OptimalSubvarieties.N.compOfEqDifferentiableAtGt a.b hT M i.1).mul_const (θ y i.2)) (i₀ := ((none, c₀), j₀))
    fun t h => ⟨⟨hT.2 t h, hp.2⟩, mul_ne_zero (r1 t h).1 hj⟩
  have a4Impl := a3 1 _ (addBound _ h2) fun j => (submoduleInProof_20 fun i => (j i, j₀)).imp fun P u => ⟨u.1, fun t ht => by
    simpa only [totalDegreeEqAeval, intermediateFieldIdentity, mul_div_mul_right _ _ hj] using u.2 t ht⟩
  rw [← e0] at a1 a2 a4Impl
  have instIsUltrametricDistMatrix : B.E.SubSubmoduleCondition (bkImpl (B.e ∘ .inr) ⊥) (B.filterInProof_4 (T₁ 0, y)) := (inrInProof_5 B.prodIdentity_2).inlEqMvPolynomial (filterMembership hp) (by rw [existsNumberField_2]; exact submoduleMemBot hp.2)
  have n : SubSubmoduleCondition (B := B) (𝔩, bkImpl (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨a1, instIsUltrametricDistMatrix⟩
  have ackBound_2 := (logLeMul g r B _ _ ⊥ n fun v => Iff.of_eq (congrArg (· ∈ (⊥ : CoeffConstantZeroCondition B.D.n)) (funext fun i => (inrIdentity_3 i).symm))).2
  rw [minpolyIdentityEqZero] at ackBound_2
  obtain ⟨z1Impl, z2Impl⟩ := a0 _ _ n
  have eW : W = fixedFieldMemIcc M (submoduleSubmodule (B := B) (𝔩, bkImpl (B.e ∘ .inr) ⊥) (T₁ 0, y)) := by_contra fun ne => by
    have := ((a.G.f.submoduleMatrix_13 _ _ _ (a.G.f.coeffX_2 _ _ _ _ _ m₀).1).2.2.2.2 W w1Impl).2 _ z1Impl
      ((submoduleExpSym _ z1Impl.1 fun t h => xMembership ((submoduleSubmoduleIff_5 hp).2 ⟨a2 t h, rfl⟩)).ssubset_of_ne ne)
    dsimp only at ackBound_2
    omega
  have hComapSubmoduleIdentity := eW.ge.trans (submoduleExpSym V (((fderivGt ⊤).1 V).1 hV).1 fun t h => (r1 t h).2)
  obtain ⟨s1, s2⟩ := submoduleSubmoduleMembership_4 a 𝒟.symm a1
  have n' : SubSubmoduleCondition (B := B) (OptimalSubvarieties.detNeAlgebraMap g 𝔲 ⊔ 𝔩, bkImpl (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨s1, instIsUltrametricDistMatrix⟩
  obtain ⟨q1Impl, q2Impl⟩ := al _ _ n' le_sup_left
  obtain ⟨k1Impl, k2Impl, k3, k4⟩ := ((l1 g r B).2 _ _).2 n'
  obtain ⟨u1, primrecGtUnpair, wittVector, -⟩ := (l1 g r B).1 𝔲 𝒟.symm _ hp
  have nm := fun x hx => (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 𝒟.symm x hx).1).1
  refine ⟨_, q1Impl, xMembership k1Impl, fun z hz => ?_, not_lt.1 fun lt => t2 (zMod_4 _ _ primrecGtUnpair.1 (fun t h => ?_) t₀ t1), fun z hz => ?_⟩
  · have realInProof_2 := OptimalSubvarieties.N.wSubsetX_2 q1Impl.1 hz
    obtain ⟨γ, i, δ, d, z₁, v, e⟩ := hz
    obtain ⟨v1, v2⟩ := (submoduleSubmoduleIff_5 hp).1 v
    obtain ⟨Z, v3, gLePow⟩ := s2 _ v1
    have hZImpl : (Z, y) ∈ B.X r := ⟨v3.1, hp.2⟩
    exact OptimalSubvarieties.N.ackMembershipMembership hV (hComapSubmoduleIdentity (xMembership ((submoduleSubmoduleIff_5 (z := (Z, y)) hp).2 ⟨v3, rfl⟩))) realInProof_2
      ((sep _ hZImpl z realInProof_2).2 ⟨γ, i, δ, d, z₁, (submoduleSubmoduleEqSubmodule a sumMemMap 𝒟.symm hZImpl).2 ⟨gLePow, v2⟩, e⟩)
  · refine ((k4 _ primrecGtUnpair).2.2.2.2 ?_ ((submoduleSubmoduleIff_5 (z := (T t, y)) hp).2 ⟨OptimalSubvarieties.submoduleSubmoduleInclusion le_sup_right _ (a2 t h), rfl⟩)).1
    rw [inf_eq_right.2 (show ((OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_sup_left, bot_le⟩), wittVector]
    omega
  · obtain ⟨γ, i, δ, d, z₁, v, rfl⟩ := hz
    obtain ⟨m1, -, prodEqMul⟩ := submoduleSubmoduleIdentity_2 traceMemSpan l1 𝒟.symm (OptimalSubvarieties.baseVarInProof_2 a.l i) (subMembershipLePow x₀.lv _ h3 d) (k2Impl v)
    have y1Impl := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have hRLeY := (k3 z₁ v).2.2.2 𝔲 le_sup_left
    have maxInProof := (((((l1 g r B).2 _ _).2 (k4 _ (nm _ hp)).1).2.2.2 _ primrecGtUnpair).2.2.1)
    rw [inf_eq_right.2 (show ((OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), wittVector] at maxInProof
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ y1Impl y2 prodEqMul hRLeY maxInProof q2Impl
end MixedShimura
