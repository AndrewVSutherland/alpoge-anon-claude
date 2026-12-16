import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.MixedCaseAssembly.MonoDepGt

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Module Matrix Metric Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}
theorem _root_.ModSpecTheory.aevalEqZero_6 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) (fderivGt : ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof) (al : ModSpecTheory.MatrixOptCondition infinitePlaceInProof) : ModSpecTheory.InfinitePlaceBaseCondition infinitePlaceInProof fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, SubSubmoduleCondition l x →
    Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧ dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) = minpolyIdentity l x := fun g =>
  MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (MixedSiegelBounds.SubringSubCondition_4.depGt (fderivGt g) (al g)) (lb.valueEqZero_17 g)) fun M _ ⟨⟨fderivGt, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) = ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) := funext fun W => propext
      ((((fderivGt r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := OptimalSubvarieties.N.wSubsetX_2 c u
        obtain ⟨v1, v2⟩ := (submoduleSubmoduleEqSubmodule a sumMemMap 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.extInProof_3 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [OptimalSubvarieties.submoduleMatrix_6] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [OptimalSubvarieties.distBound_6]) v2]))
    have e1 : Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) = Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) := by unfold SiegelModularVarieties.F.Subvariety; rw [e]
    have e2 : dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) = dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) := by unfold SiegelModularVarieties.F.dim SiegelModularVarieties.F.chains; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (botBound a _)
end MixedShimura
end
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Module Matrix Metric Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}
theorem _root_.ModSpecTheory.monoDepGt_7 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (sumMemMap : SubMembershipIsFormCondition) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (logLeMul : SubgroupZModMinpolyIdentityCondition) (fderivGt : ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof) (finsuppAntidiagIffDegree : ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof) (al : ModSpecTheory.MatrixOptCondition infinitePlaceInProof) : ModSpecTheory.InfinitePlaceClosedCondition_2 infinitePlaceInProof := by
  intro g
  refine MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (MixedSiegelBounds.SubringSubCondition_4.depGt (MixedSiegelBounds.SubringSubCondition_4.depGt (fderivGt g) (al g)) (MixedSiegelBounds.SubringSubCondition_4.depGt (finsuppAntidiagIffDegree g) (ModSpecTheory.aevalEqZero_6 lb a sumMemMap fderivGt al g)))
    (MixedSiegelBounds.SubringSubCondition_4.depGt (lb.good g) (lb.as g))) ?_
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
end
