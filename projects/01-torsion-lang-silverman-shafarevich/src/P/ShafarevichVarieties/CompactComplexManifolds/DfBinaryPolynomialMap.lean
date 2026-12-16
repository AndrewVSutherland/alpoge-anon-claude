import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.NormIdentity
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ProjectiveVarieties.Hodge
namespace OfFunCondition_2
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z₀ Z : submonoidInProof_2 n} {K₀ : ModelInProof G Z₀} {K : ModelInProof G Z}
  {Φ : Z₀.M ≃ₜ Z.M}

theorem aevalIdentity_24 (d2 : SubmonoidConditionRepCondition) (d3 : SubmonoidConditionSourceCondition) {e : K.S →L[ℂ] K₀.S} {e' : K₀.S →L[ℂ] K.S} (he : TargetRepCondition K₀ K Φ e) (r : ∀ u, e (e' u) = u)
    {X : K.S →L[ℂ] K.S} {X₀ : K₀.S →L[ℂ] K₀.S} {a : Z.M → V →L[ℂ] V} {a₀ : Z₀.M → V →L[ℂ] V} (hX : K.SubmoduleCondition_5 X a) (hValuationIdentity_3 : K₀.SubmoduleCondition_5 X₀ a₀)
    (h : ∀ x, ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c ∧ SourceChartAtCondition_2 (pNeNatDegree_2 Φ c) ∧ Φ x ∈ c.source ∧ G.toPChartAt a c (c (Φ x)) = G.toPChartAt a₀ (pNeNatDegree_2 Φ c) (c (Φ x))) :
    depInProof_6 e e' X = X₀ := by
  have key : ∀ s, e (X s) = X₀ (e s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c, sc, constantCoeffEqAdd, m, q⟩ := h x
    have m₀ : x ∈ (pNeNatDegree_2 Φ c).source := ⟨trivial, m⟩
    have t : c (Φ x) ∈ c.target := c.map_source m
    have t₀ : c (Φ x) ∈ (pNeNatDegree_2 Φ c).target := (pNeNatDegree_2 Φ c).map_source m₀
    have e1 : G.rep (K.ι (X s)) c (c (Φ x)) = G.toPChartAt a c (c (Φ x)) (G.rep (K.ι s) c (c (Φ x))) := by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (hX s)]
      exact (((d3 n V G Z).2.1 c sc _ t).1 a).2.1 (K.ι s)
    have e2 : G.rep (K₀.ι (X₀ (e s))) (pNeNatDegree_2 Φ c) (c (Φ x)) = G.toPChartAt a₀ (pNeNatDegree_2 Φ c) (c (Φ x)) (G.rep (K₀.ι (e s)) (pNeNatDegree_2 Φ c) (c (Φ x))) := by
      rw [show K₀.ι (X₀ (e s)) = fun x => a₀ x (K₀.ι (e s) x) from funext (hValuationIdentity_3 (e s))]
      exact (((d3 n V G Z₀).2.1 _ constantCoeffEqAdd _ t₀).1 a₀).2.1 (K₀.ι (e s))
    have e3Impl : G.rep (K₀.ι (e (X s))) (pNeNatDegree_2 Φ c) (c (Φ x)) = G.rep (K₀.ι (X₀ (e s))) (pNeNatDegree_2 Φ c) (c (Φ x)) := by
      rw [he c sc (X s) _ t, e1, e2, he c sc s _ t, q]
    have w1Impl := (((d2 n V G Z₀).1 (K₀.ι (e (X s))) x).2 _ constantCoeffEqAdd m₀).1
    have w2Impl := (((d2 n V G Z₀).1 (K₀.ι (X₀ (e s))) x).2 _ constantCoeffEqAdd m₀).1
    have submoduleExpSym := congrArg (G.Γ (chartAtInProof (pNeNatDegree_2 Φ c) (c (Φ x)))) e3Impl
    exact w1Impl.trans (submoduleExpSym.trans w2Impl.symm))
  exact ContinuousLinearMap.ext fun u => (key (e' u)).trans (congrArg X₀ (r u))

end OfFunCondition_2

theorem dfBinaryPolynomialMap : BinaryPolynomialSourceConditionSub → SubmonoidModelCondition_2 := by
  intro H n V _ _ _ G Z K Z₀ K₀ Φ discriminantDeriv sc
  obtain ⟨differentiableOnGtEval, differentiableAtGtTop⟩ := (H.colIdentityMemValuationSubring n Z₀ Z Φ).2 discriminantDeriv
  obtain ⟨df', -⟩ := (H.colIdentityMemValuationSubring n Z₀ Z Φ).1 differentiableOnGtEval
  obtain ⟨e, he, -⟩ := H.BinaryPolynomialImpl n V G Z K Z₀ K₀ Φ differentiableOnGtEval
  obtain ⟨e', heImpl, -⟩ := H.BinaryPolynomialImpl n V G Z₀ K₀ Z K Φ.symm df'
  have iso := (H.subIff n V G Z K Z₀ K₀ Φ differentiableOnGtEval e e' he heImpl).1
  have spanBound := H.ModelSpecCondition n V G Z K Z₀ K₀ Φ differentiableOnGtEval e e' he heImpl sc
  obtain ⟨p, b', f'⟩ := (H.IdealMvPolynomialCondition_5 n V G Z).2 K
  obtain ⟨p₀, cMulXEqMonomial_3, f₀'⟩ := (H.IdealMvPolynomialCondition_5 n V G Z₀).2 K₀
  have smImpl : ∀ (Z : submonoidInProof_2 n) (c : EtaleCoordinates n Z.M), SourceChartAtCondition c → SourceChartAtCondition_2 c := fun Z c h => ((H.D1 n Z).1 c h).1
  have matrixInProof_63 : ∀ (Z : submonoidInProof_2 n) (K : ModelInProof G Z), K.SubmoduleCondition_5 K.P.N fun _ => G.N := fun Z K =>
    (H.repCondition n V G Z K).1 (fun _ => G.N) ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
  have cN : depInProof_6 e e' K.P.N = K₀.P.N := OfFunCondition_2.aevalIdentity_24 H.D2 H.MatrixIntermediateFieldCondition_2 he iso.right (matrixInProof_63 Z K) (matrixInProof_63 Z₀ K₀) fun x => by
    obtain ⟨c, hc, m⟩ : ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition c ∧ Φ x ∈ c.source := ⟨_, Z.differentiableAtGtTop (Φ x), mem_chart_source _ _⟩
    have m₀ : x ∈ (pNeNatDegree_2 Φ c).source := ⟨trivial, m⟩
    have t₀ : c (Φ x) ∈ (pNeNatDegree_2 Φ c).target := (pNeNatDegree_2 Φ c).map_source m₀
    exact ⟨c, smImpl Z c hc, smImpl Z₀ _ (differentiableAtGtTop c hc), m, ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c hc _ (c.map_source m)).2.2.1.trans
      ((H.MatrixIntermediateFieldCondition_2 n V G Z₀).2.2.1 _ (differentiableAtGtTop c hc) _ t₀).2.2.1.symm⟩
  refine ⟨(H.MvPowerSeriesSliceCondition K.S K.P K₀.S K₀.P e e' _ _ b' cMulXEqMonomial_3 p p₀ iso f' f₀').1, fun r r₀ b b₀ f f₀ μ μ₀ h => ?_⟩
  obtain ⟨-, -, inv, -⟩ := H.MvPowerSeriesSliceCondition K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀
  obtain ⟨-, c2, -, ofNatCond⟩ := H.IsStrictTotalOrderCondition K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀ cN
  obtain rfl : r = r₀ := (H.MvPowerSeriesSliceCondition K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀).1
  have k : ModelCondition_2 μ := fun z => by
    obtain ⟨c, W, a, -⟩ := h (Φ.symm z)
    rw [Φ.apply_symm_apply] at a
    exact ⟨c, W, a⟩
  have k₀ : ModelCondition_2 μ₀ := fun x => by
    obtain ⟨c, W, -, a⟩ := h x
    exact ⟨_, W, a⟩
  obtain ⟨a1, -, a3, -⟩ := H.K1 n V G Z K μ k
  have matrixInProof_23 : depInProof_6 e e' (K.flipCondition μ) = K₀.flipCondition μ₀ := OfFunCondition_2.aevalIdentity_24 H.D2 H.MatrixIntermediateFieldCondition_2 he iso.right a1 (H.K1 n V G Z₀ K₀ μ₀ k₀).1 fun x => by
    obtain ⟨c, W, ⟨h1, h2, h3⟩, g1, g2, continuousLinearMapInProof⟩ := h x
    refine ⟨c, smImpl Z c h1, smImpl Z₀ _ g1, h2, ?_⟩
    have u0 : normLeSingle (chartAtToP μ₀ (pNeNatDegree_2 Φ c) (c (Φ x))) = normLeSingle (fderiv ℝ W (c (Φ x))) := continuousLinearMapInProof.self_of_nhds.2
    have u := h3.self_of_nhds.2.trans u0.symm
    have t₀ : c (Φ x) ∈ (pNeNatDegree_2 Φ c).target := (pNeNatDegree_2 Φ c).map_source g2
    rw [(((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c h1 _ (c.map_source h2)).2.2.2.2.2.2.1 μ).1, (((H.MatrixIntermediateFieldCondition_2 n V G Z₀).2.2.1 _ g1 _ t₀).2.2.2.2.2.2.1 μ₀).1]
    unfold NormedAddCommGroupNormedSpaceCond.flipCondition
    rw [u]
  have ofNatCond_2 := c2 _ a3
  rw [ofNatCond spanBound] at inv ofNatCond_2
  have q := OfFunCondition_2.traceIdentity_5 (matrixInProof_100 b (K.flipCondition μ)) inv
  rw [ofNatCond_2, matrixInProof_23] at q
  have v1 := ((H.M0 _).2 (matrixInProof_100 b (K.flipCondition μ)) (matrixInProof_100 b (K.flipCondition μ))).1
  have v2 := ((H.M0 _).2 (matrixInProof_100 b₀ (K₀.flipCondition μ₀)) (matrixInProof_100 b₀ (K₀.flipCondition μ₀))).1
  exact OfFunCondition_2.normIdentity_28 (v1.trans (q.symm.trans v2.symm))

end ProjectiveVarieties.Hodge
