import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.ChartAtHasFDerivAtConst

open MvPolynomial MeasureTheory Filter Topology Matrix

namespace ProjectiveVarieties.Hodge
open hDataConditionGt_3

theorem dataConditionGt_3 : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.submoduleEqTop J D.ϑ D.ν := fun o σ J J' _ _ D ok p U G G' P comapIffValuation y hy s hs => by
  obtain ⟨pj, -, evalEqSuccAbove⟩ := ok (G' y) (o.aLeCard _ _ _ _ _ _ J' U G' comapIffValuation.top y hy)
  have pa := comapIffValuation.patch y hy
  obtain ⟨evalEqSuccAbove, mp, pf⟩ := evalEqSuccAbove (G y) (P y) pa
  obtain ⟨e, γ, -, cn⟩ := comapIffValuation.base.canonical
  rw [(o.ContainsSpecialLinearCardCondition_11 σ J J' D ok p U G G' P comapIffValuation y hy).2]
  refine int o.EvalEvalCondition (D.K (G' y)).integralIdentity (g := fun x => (∑ i, D.γ (G' y) (P y) i x).det.re) (Real.sqrt_nonneg _) (by positivity) (fun _ => sq_nonneg _) ?_ fun x => ?_
  · have := (o.hMap_68 _ _ (fun x => ∑ i, D.γ (G' y) (P y) i x) fun x => ⟨_, (D.Z (G' y)).differentiableAtGtTop x, mem_chart_source _ x,
      mvPolynomialEqSubtype o.toDepConditionSourceData.toSubmoduleZModSourceData.toPostCarrier.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2.toMatrixConditionSubmonoidSingleData fun i =>
        let ⟨q, hq⟩ := ((pf i).1 x).2 _ ((D.Z (G' y)).differentiableAtGtTop x) (mem_chart_source _ x); ⟨_, ((pf i).2 _ q x hq).2⟩⟩).comp (Continuous.prodMk_right 0)
    simpa [Function.comp_def] using this
  have hc := (D.Z (G' y)).differentiableAtGtTop x
  obtain ⟨r1, r2⟩ := submoduleRefl o.D1 _ x
  obtain ⟨q, natDegreeEqEval⟩ := (pj.differentiableAtGtTop _).1 hc x (mem_chart_source _ x)
  generalize chartAt (E (σ.r * σ.n)) x = c at hc r1 r2 natDegreeEqEval
  have on : ∀ᶠ z in 𝓝 (c x), subringInProof_3 (gen (G' y)) (RingHom.id ℂ) (q z) := natDegreeEqEval.2.mono fun z hz => (o.sourceInProof_3 _ _ (G' y) _).1.2 hz.2.1
  have analyticAtGtPolynomial := natDegreeEqEval.2.self_of_nhds.1.1
  obtain ⟨β, hβ⟩ := (pa.pts ℂ _ _ on.self_of_nhds).1
  obtain ⟨a1, a2⟩ := (o.SubmoduleMatrixCondition_2 σ J J' (G y) (G' y) (P y) _ _ pa pj).2.2 q (c x) β analyticAtGtPolynomial hβ
  have ev : ∀ i, ∀ᶠ z in 𝓝 (c x), subringInProof_3 (gen (G y)) (RingHom.id ℂ) ((P y).mvPolynomialEqAeval (RingHom.id ℂ) β (q z) i) ∧ (P y).mvPolynomialEqAeval (RingHom.id ℂ) β (q z) i (σ.l β i) = 1 := fun i => by
    obtain ⟨A, b, -⟩ := aevalEqPolynomial analyticAtGtPolynomial.differentiableAt ((P y).h β)
    filter_upwards [on, b.continuousAt.eventually_ne hβ] with z a b
    refine ⟨((pa.pts ℂ _ _ a).2 β b).1 i, ?_⟩
    rw [GenData.mvPolynomialEqAeval, ((pa.hom β).2.2 i).1]
    exact div_self b
  choose T T1 T2Impl using fun i => finrankIffProjectiveVarieties (cn y hy) (ev i).self_of_nhds.1
  have eg : ∀ i, D.γ (G' y) (P y) i x = finiteDimensionalAdjoin (fun z => (P y).mvPolynomialEqAeval (RingHom.id ℂ) β (q z) i) (c x) := fun i => by
    have := ((pf i).2 _ _ _ (((o.DerivationMvPowerSeriesCondition σ J J' (G y) (G' y) (P y) _ _ pa pj 1 (by simp)).2 _ mp).2 c q x β i hc natDegreeEqEval hβ)).1.self_of_nhds
    simpa only [r2, one_mulVec] using this
  rw [← r1 (D.Ω (G' y) (P y)), evalEqSuccAbove.2 c q x β hc natDegreeEqEval hβ, a2, Finset.sum_congr rfl fun i _ => eg i]
  refine o.hMap_64 _ _ _ (fun i => (P y).mvPolynomialEqAeval (RingHom.id ℂ) β (q (c x)) i) T (fun i => natAbsEqFactorial (fun z => (P y).mvPolynomialEqAeval (RingHom.id ℂ) β (q z) i) (c x)) (σ.l β) (σ.S β) _ s
    (fun i => ⟨T1 i, (T2Impl i _).2 ?_, (ev i).self_of_nhds.2, fun a => (aevalNeElim (a1 i).differentiableAt (ev i) a).imp_left (T2Impl i _).2⟩)
    fun w hw => hs _ natDegreeEqEval.2.self_of_nhds.2.1 β hβ w fun i => ⟨fun a => (T2Impl i _).1 ((hw i).1 a), (hw i).2⟩
  have l := o.sourceInProof_3 _ _ (G y) ((P y).mvPolynomialEqAeval (RingHom.id ℂ) β (q (c x)) i)
  have m := l.1.1 (ev i).self_of_nhds.1
  exact (l.2.1 m _).2 (l.2.2.2.2 _ (comapIffValuation.base.form y hy) m).1

end ProjectiveVarieties.Hodge
