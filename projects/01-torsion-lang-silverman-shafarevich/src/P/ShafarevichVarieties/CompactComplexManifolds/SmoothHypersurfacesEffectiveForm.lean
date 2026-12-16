import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.SourceDisjointed

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties.Hodge

theorem smoothHypersurfacesEffectiveForm_3 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionSourceCondition → SubmonoidCondition_5 := by
  intro L ch tendstoGtCoeff n Z
  obtain ⟨m, ⟨G⟩⟩ := L.submonoidInProof n
  obtain ⟨c1, -, c3Impl, ofNatCond, -⟩ := ch n Z
  have := submonoidCondition.volumeMeasure n
  have g := fun x => (L.EvalEvalCondition n).2.1 _ (Z.pos x)
  obtain ⟨μ, a, b, h⟩ := submonoidCondition.integralIdentity volume (SourceChartAtCondition_2 (n := n) (M := Z.M)) (fun c y => (toP c y).det * (Z.g (c.symm y)).det.re)
    (fun c s y p => mul_pos (c3Impl c s y p).2.2 (g _).1) (fun x => ⟨_, (c1 _ (Z.differentiableAtGtTop x)).1, mem_chart_source _ x, by
      refine (submonoidCondition.continuousAtGtDet fun j k => (((tendstoGtCoeff n _ G Z).2.2.1 _ (Z.differentiableAtGtTop x) _ (mem_chart_target _ x)).2.1 j k).continuousAt).congr ?_
      filter_upwards [chart_target_mem_nhds (E n) x] with y p
      rw [pullToP, (((L.EvalEvalCondition n).1 _ ((c1 _ (Z.differentiableAtGtTop x)).2 y p).1).2.2.2.2.2 _).2.2.1, Complex.re_ofReal_mul]⟩)
    fun c c' s s' x p => by
      obtain ⟨d, e, f, -⟩ := ofNatCond c c' s s' x p
      refine ⟨d.of_le (by exact_mod_cast le_top), ?_⟩
      change (toP c (c x)).det * (Z.g (c.symm (c x))).det.re = |(algebraicIndependentEqZero c c' (c x)).det| * ((toP c' (c' x)).det * (Z.g (c'.symm (c' x))).det.re)
      rw [f, submonoidCondition.detIdentity_37, c.left_inv p.1, c'.left_inv p.2, abs_of_pos e]
      ring
  refine ⟨μ, a, b, fun c s F hF A p q => (h c s F hF A p q).trans (congrArg _ (funext fun y => ?_))⟩
  rw [Complex.ofReal_mul, ← (g _).2.1]

end ProjectiveVarieties.Hodge
