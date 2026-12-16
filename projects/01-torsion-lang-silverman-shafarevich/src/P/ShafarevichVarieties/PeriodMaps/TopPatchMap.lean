import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
theorem topPatchMap : DepConditionSourceData → DataConditionProjectiveVarieties_5 := by
  intro o σ J J' _ _ D hD p U G G' P hc y hy
  obtain ⟨-, h1, h2⟩ := hD (G' y) (o.aLeCard _ _ _ _ 0 0 J' U G' hc.top y hy)
  have t := (h2 (G y) (P y) (hc.patch y hy)).1.1
  obtain ⟨b, -, ι, fr, -, h⟩ := h1 _ rfl
  obtain ⟨-, powBoundInProof, -, mulBoundInProof_4, powBoundInProof_18⟩ := o.hMap_34 _ _ D.𝒢 _ (D.K (G' y)) _ t
  obtain ⟨-, -, -, -, -, -, -, modelInProof_4, -, -, hCardBound_3⟩ := o.SubmoduleSpanCondition_5 _ _ ((o.IdealMvPolynomialCondition_5 _ _ D.𝒢 _).2 (D.K (G' y))).1 _ b fr
  refine ⟨(o.hMap_57 _ _ D.𝒢 _ (D.K (G' y)) _ t).1, ?_⟩
  rw [valuationBound_10, h (P y) 0 _ (fun i => i.elim0) fun i => i.elim0, LinearIsometry.norm_map, ← powBoundInProof_18, ← Completion.norm_coe ((D.K (G' y)).top _),
    ← (modelInProof_4 _).2.1 (hCardBound_3 _ powBoundInProof mulBoundInProof_4), ModelInProof.idealInclusion, List.ofFn_zero, List.map_nil, List.prod_nil, one_mulVec]
  exact EuclideanSpace.norm_sq_eq _

end ProjectiveVarieties.Hodge
