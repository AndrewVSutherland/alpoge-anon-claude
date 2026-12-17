import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.DatumProducts.PaTgt

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.MatrixSpanBoundCondition
open PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.L PureShimura.Dt Matrix Module
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2)
variable {D D' E : Dt} {σ : ℂ ≃+* ℂ} {T : ExpSymYData D} {T' : ExpSymYData D'} {P : ExpSymYData E}
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem _root_.ModSpecTheory.monoBase {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) (S : EvenAevalIdentityValuationData) : ModSpecTheory.InfinitePlaceIsAlgebraicCondition infinitePlaceInProof S := by
  refine fun g => MixedSiegelBounds.SubringSubCondition_4.mono (lb.good g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 maxLeMaxRightMap B => ?_
  obtain ⟨boundedDegreePolynomial, al⟩ := (S.C B.D).base M M0 maxLeMaxRightMap
  obtain ⟨isOfFinOrderInProof_8, z0, pairIdentity⟩ := monicEqAlgebraMap (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.1 (OptimalSubvarieties.powMemAlgebraicNumbers M0)) al
  obtain ⟨ζ, z, f⟩ := monicEqAlgebraMap z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := pairIdentity σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.conjInProof g r M M0 hg.overSpec σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 maxLeMaxRightMap s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := matrixMapMul_2 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := cDistinct_2 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.evalIffFilter h.2.1.1) (boundedDegreePolynomial.model.ne _ h.2.1.2)
    (mulNeZeroSmulSmul (invNeZeroSmulSmul c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, continuousLinearMapInProof, e'⟩ := (boundedDegreePolynomial.sep p c2.2.1 _ h.2.1.2).1 h2
  have nlImpl : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, SiegelModularVarieties.spanBound M (OptimalSubvarieties.rankLeMinpoly T) = fun k => OptimalSubvarieties.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have mapDomainEqDegree : OptimalSubvarieties.rankLeMinpoly w = OptimalSubvarieties.rankLeMinpoly T := by
    rw [(((a.l.extInProof_3 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.distBound_6]
  obtain ⟨v, m1, c3Impl⟩ := existsIsIntegralCoreCondition a.G hg maxLeMaxRightMap s1 (τ := OptimalSubvarieties.rankLeMinpoly x.1) (τ' := OptimalSubvarieties.rankLeMinpoly x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine mulNeZeroSmulSmul (y := SiegelModularVarieties.spanBound M (OptimalSubvarieties.rankLeMinpoly T)) ?_ ?_
    · rw [nlImpl _ hx.1, nlImpl _ c1.2.1]; exact mulDivCancelMatrixGt _ c1.2.2
    · rw [← mapDomainEqDegree, nlImpl _ g2.1, nlImpl _ h.2.1.1, e]; exact mulDivCancelMatrixGt _ ((((a.b.extInProof_2 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨DifferentiableExpSubmoduleDimData, t1, t2⟩ := y.uniformPoints_3 g _ _ _ B.singleIdentity_6
  obtain ⟨u1, prodEqMul, -⟩ := t2 σ _ _ v m1 c3Impl
  obtain ⟨z', primrecGtUnpair, modelInProof, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.filterInProof_4 x) (filterMembership hx)
  have sizeInProof := ((y.m0 _ (linExpSym (S.C B.D)) σ _ _ u m).2.2.1 δ (subMembershipLePow maxLeMaxRightMap continuousLinearMapInProof)).1
  rw [← e'] at sizeInProof
  exact inlMemInr y B.prodIdentity_2 (P := linExpSym (S.C B.E)) (y.psImpl g _ _ _ B.singleIdentity_6 DifferentiableExpSubmoduleDimData t1 _ _) (y.pc _ _ _ (S.C B.D)) prodEqMul sizeInProof modelInProof
end MixedShimura.MatrixSpanBoundCondition
end
