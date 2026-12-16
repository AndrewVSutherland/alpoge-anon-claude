import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
theorem dataConditionGtConst : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.const J D.ν ∧ submoduleResidueField.evalIffFilter J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy => ?_, fun p U G G' P hc y hy z => ?_⟩
  · have h := fun t ht => (hD (G' t) (o.aLeCard _ _ _ _ 0 0 J' U G' hc.top t ht)).2.2 (G t) (P t) (hc.patch t ht)
    obtain ⟨O, derivationGtGt, hEvalIdentity_4, Φ, μ', mt, -, tr⟩ := o.hasSumTerm σ J J' D hD p U G G' P hc y hy
    obtain ⟨k, O', θ', x, hPatch_2, hi, rk⟩ := o.ContainsSpecialLinearCardCondition_8 σ J J' D hD p U G G' P hc y hy
    filter_upwards [tr, mt.isOpen.mem_nhds derivationGtGt, hi.isOpen.mem_nhds hPatch_2] with t a b c
    have differentiableOnGtEval := (o.Vleft _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨t, b⟩).1
    rw [DataImpl.ν, DataImpl.ν, (rk t c).1, (rk y hPatch_2).1, o.hMap_63 _ _ D.𝒢 _ (D.K (G' t)) _ (D.K (G' y)) (Φ ⟨t, b⟩) differentiableOnGtEval (mt.cls _) σ.r
      (D.γ (G' y) (P y)) (D.γ (G' t) (P t)) fun i => ⟨o.hMap_89 _ _ _ _ _ _ _ _ _ ((h y hy).2.2 i) ((h t (hEvalIdentity_4 b)).2.2 i) differentiableOnGtEval (a b i),
        fun x => (((h y hy).2.2 i).1 x).1, fun x => (((h t (hEvalIdentity_4 b)).2.2 i).1 x).1⟩]
  · obtain ⟨pj, -, h⟩ := hD (G' y) (o.aLeCard _ _ _ _ 0 0 J' U G' hc.top y hy)
    obtain ⟨addBound_2, e⟩ := o.ContainsSpecialLinearCardCondition_11 σ J J' D hD p U G G' P hc y hy
    have v₀ := (D.K (G' y)).integralIdentity.1
    have v₁ := (D.K (G' y)).integralIdentity.2.1
    have evalIdentity_4 := fun x => ((o.EvalEvalCondition _).2.1 _ ((D.Z (G' y)).pos x)).1
    rw [z, norm_zero, zero_pow two_ne_zero] at e
    have e1 := (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (sq_nonneg _) (evalIdentity_4 x).le)
      (addBound_2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 e.symm
    have e2 := (addBound_2.ae_eq_iff_eq _ continuous_zero).1 e1
    have e3Impl : D.Ω (G' y) (P y) = 0 := funext fun x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 (congrFun e2 x)).resolve_right (evalIdentity_4 x).ne'))
    have t := (h (G y) (P y) (hc.patch y hy)).1
    rw [e3Impl] at t
    exact (o.SubmoduleMatrixCondition_2 σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) pj).2.1 t

end ProjectiveVarieties.Hodge
