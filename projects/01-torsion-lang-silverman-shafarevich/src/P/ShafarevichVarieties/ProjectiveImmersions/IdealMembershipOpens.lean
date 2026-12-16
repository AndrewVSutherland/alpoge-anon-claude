import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
import P.ShafarevichVarieties.ProjectiveImmersions.Chart

noncomputable section
open Filter Topology

namespace ProjectiveVarieties.Hodge

theorem idealMembershipOpens : AddSubmonoidIsOpenCondition := by
  intro n N k d J G Ω D O l L P g ne
  refine ⟨_, finitePlaceLeHeight.idealMembership_2 l g.opensImpl.1, fun q => L (finitePlaceLeHeight.idealEqLog l q), L.continuous.comp_continuousOn ((finitePlaceLeHeight.continuousOnDistinct_2 l).mono Set.inter_subset_left),
    fun t m h M _ ε e => ?_⟩
  have analyticAtGtPolynomial : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, t)) y := fun y q =>
    AnalyticAt.comp (g := P) (f := fun y => (y, t)) (g.analyticAtGtPolynomial (y, t) ⟨q, m⟩) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c, c1, c2, c3Impl, ofNatCond⟩ := finitePlaceLeHeight.chartImpl (pj := continuousLinearMapProj) (fun _ _ _ => rfl) l (C := coneImpl (G t)) (p := fun y => P (y, t)) g.opensImpl.1 g.opensImpl.2.1 ne L
    (fun y q => (analyticAtGtPolynomial y q).continuousAt.continuousWithinAt) (fun z q => ⟨q.1, fun a a0 => ⟨smul_ne_zero a0 q.1, fun j => finitePlaceLeHeight.hom (h j) a (q.2 j)⟩⟩)
    (fun y q => ⟨(g.mem y q t m).1, (g.mem y q t m).2.1, (g.mem y q t m).2.2.1⟩) (g.gEqInl t m) e.1 e.2
  refine ⟨c, c1, c2, fun x q => ?_⟩
  have r : c x ∈ D := c1 ▸ c.map_source q
  refine ⟨c3Impl x, ((ofNatCond _ r).trans (congrArg ε (c.left_inv q))).symm, q, ?_⟩
  filter_upwards [g.opensImpl.2.1.mem_nhds r] with y s
  refine ⟨⟨analyticAtGtPolynomial y s, finitePlaceLeHeight.imm l L (analyticAtGtPolynomial y s) ?_⟩, (g.mem y s t m).1.1, ofNatCond y s, (g.mem y s t m).2.2.2⟩
  filter_upwards [g.opensImpl.2.1.mem_nhds s] with z u
  exact ⟨(g.mem z u t m).2.1, (g.mem z u t m).2.2.1⟩

end ProjectiveVarieties.Hodge
