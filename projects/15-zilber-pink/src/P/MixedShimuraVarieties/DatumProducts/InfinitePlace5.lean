import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.MixedCaseAssembly.InfinitePlace

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Module Matrix Metric Filter Topology MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData OpensDifferentiableAtToMulData MvPolynomialMetricCondition Pt)
open OptimalSubvarieties (detNeAlgebraMap)
open OptimalSubvarieties.N (analyticOnNhdBall_2 ballGt ballIff restrictImpl_2 preimageDifferentiable valueNeZero_13 evalMonomialMonomialGt wSubsetX_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}
set_option maxHeartbeats 800000 in
theorem _root_.ModSpecTheory.infinitePlaceInProof_11 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (finsuppAntidiagIffDegree : ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof) (as : ModSpecTheory.BaseMetricCondition infinitePlaceInProof) (al : ModSpecTheory.MatrixOptCondition infinitePlaceInProof) : ModSpecTheory.InfinitePlaceClosedCondition_3 infinitePlaceInProof := fun g =>
    MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (MixedSiegelBounds.SubringSubCondition_4.depGt (lb.good g) (al g)) (MixedSiegelBounds.SubringSubCondition_4.depGt (as g) (finsuppAntidiagIffDegree g)))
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
end
