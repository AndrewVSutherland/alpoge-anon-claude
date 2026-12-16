import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.Chart

open MvPolynomial MeasureTheory Filter Topology

namespace ProjectiveVarieties.Hodge
open hDataConditionGt

theorem dataConditionGt : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.eNNRealLeMetric J D.ϑ := fun o σ J J' _ _ D ok p U G G' P comapIffValuation ne => by
  obtain ⟨Q, β, A, h1, h2⟩ := o.MvPolynomialContainsSpecialLinear σ J J' p U G G' P comapIffValuation ne
  refine ⟨fun i => equivPerm p finProdFinEquiv ⁻¹' A i, fun i => Q i ∘ equivPerm p finProdFinEquiv, β,
    fun i => ⟨(equivPerm p finProdFinEquiv).continuous.measurable (h1 i).1, fun z hz => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, ⟨Ω, D, O, l, L, g, s, s'⟩, h⟩ := h1 i
    refine ⟨s (s' hz).2, (g.analyticAtGtPolynomial _ (s' hz)).comp ((equivPerm p finProdFinEquiv).analyticAt z), (h _ hz).1, ?_, fun i' z' hz' t e e' => ?_⟩
    · filter_upwards [(equivPerm p finProdFinEquiv).continuous.continuousAt.preimage_mem_nhds ((g.opensImpl.2.1.prod g.opensImpl.2.2).mem_nhds (s' hz))] with q hq
      exact (g.mem _ hq.1 _ hq.2).1.1
    · exact ((h _ hz).2 i' _ hz' t e e').imp_right fun a => injectiveEquivPerm _ a
  obtain ⟨pj, -, evalEqSuccAbove⟩ := ok (G' y) (o.aLeCard _ _ _ _ _ _ J' U G' comapIffValuation.top y hy)
  obtain ⟨evalEqSuccAbove, -⟩ := evalEqSuccAbove (G y) (P y) (comapIffValuation.patch y hy)
  have mBImpl : ∀ i, MeasurableSet {w | (w, y) ∈ A i} := fun i => measurable_prodMk_right (h1 i).1
  rw [(o.ContainsSpecialLinearCardCondition_11 σ J J' D ok p U G G' P comapIffValuation y hy).2]
  refine ((o.hMap_57 _ _ D.𝒢 _ (D.K (G' y)) _ evalEqSuccAbove.1).2 (fun i => {x | ∃ w ∈ {w | (w, y) ∈ A i}, D.ε (G' y) x = continuousLinearMapProj (Q i (w, y))}) (fun i => {w | (w, y) ∈ A i})
    (fun i w => (P y).natDegreeIdentity (RingHom.id ℂ) (β i) (Q i (w, y)) (vEqZero (fun w => Q i (w, y)) w)) (fun x => ?_) fun i => ⟨mBImpl i, fun ⟨x, w, hw, _⟩ => ?_⟩).trans
    (le_of_eq (tsum_congr fun i => ?_))
  · obtain ⟨z, hz, e⟩ : D.ε (G' y) x ∈ continuousLinearMapProj '' coneImpl (G' y) := pj.lines.2 ▸ Set.mem_range_self x
    obtain ⟨i, w, a, m, rfl⟩ := h2 y hy z hz
    exact ⟨i, w, m, e.symm.trans ((o.sourceInProof_3 _ _ (G' y) _).2.2.1 a (left_ne_zero_of_smul hz.1))⟩
  · obtain ⟨-, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    obtain ⟨c, c1, c2, c3Impl⟩ := chartImpl o.finitePlaceLeHeight g pj (B := {w | (w, y) ∈ A i}) (fun w hw => s' hw) ⟨w, hw⟩
    refine ⟨c, c1, c2, fun x hx => ?_⟩
    have hx := c2.le hx
    have t := evalEqSuccAbove.2 c (fun w => Q i (w, y)) x (β i) c1 (c3Impl x hx.1) (h (c x, y) hx.2).1
    exact t
  · obtain ⟨m, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    rw [volumePreservingArrowCongrMem finProdFinEquiv]
    refine setLIntegral_congr_fun (measurable_prodMk_left ((equivPerm p finProdFinEquiv).continuous.measurable m)) fun z hz => ?_
    have e := funext (fderivIdentity_46 finProdFinEquiv (Q i) y z (g.analyticAtGtPolynomial _ (s' hz)).differentiableAt)
    exact congrArg (fun w => ‖(P y).natDegreeIdentity (RingHom.id ℂ) (β i) (Q i (z ∘ finProdFinEquiv.symm, y)) w‖ₑ ^ 2) e.symm

end ProjectiveVarieties.Hodge
