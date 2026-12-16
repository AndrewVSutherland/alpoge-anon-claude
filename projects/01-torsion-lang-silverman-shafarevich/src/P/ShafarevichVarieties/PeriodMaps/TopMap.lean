import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
set_option autoImplicit false

noncomputable section
open Filter Topology
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge

theorem topMapInProof_2 : DepConditionSourceData → DataConditionProjectiveVarieties_2 → DataConditionProjectiveVarieties_3 → DataConditionProjectiveVarieties := by
  intro o tm nm σ J J' _ _ D hD p U G G' P hc s hs
  have pj : ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht =>
    (hD (G' t) (o.aLeCard _ _ _ _ 0 0 J' U G' hc.top t ht)).1
  obtain ⟨O, overSpec_2, isOpenInProof_34, hEvalIdentity_4, Φ, ratFuncEqTop, mv⟩ := o.hMap_6 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s hs
  obtain ⟨μ', h1, h2, h3⟩ := o.hMap_119 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s O Φ isOpenInProof_34 overSpec_2 hEvalIdentity_4 mv
  refine ⟨O, overSpec_2, hEvalIdentity_4, Φ, μ', ⟨isOpenInProof_34, fun x t ht => ?_, h2, ?_⟩, h3,
    nm σ J J' D hD p U G G' P hc s O overSpec_2 Φ hEvalIdentity_4 ratFuncEqTop fun x => mv x s overSpec_2⟩
  · obtain ⟨A, c₀, c, φ, Q, m, x0, xA⟩ := mv x t ht
    obtain ⟨A', smulVecMul, hSmooth, sub, hF⟩ := tm σ J J' D hD p U G G' P hc s O Φ A c₀ c φ Q hEvalIdentity_4 m _ xA
    have l := h1 A' c₀ c φ Q ⟨smulVecMul, sub.trans m.sub, m.sourceInProof_4, m.differentiableAtGtTop, m.smooth.mono sub, fun q a => m.holo q (sub a),
      fun q a => m.det q (sub a), fun t y a => m.eq t y (sub a)⟩
    refine ⟨A', c₀, c, φ, ⟨l.isOpen, l.sub, l.sourceInProof_4, l.differentiableAtGtTop, l.smooth, l.holo, l.det, l.eq, l.metric, l.elimGt, ?_⟩, x0, hSmooth⟩
    rintro _ rfl
    exact hF
  · rintro _ rfl t ht
    exact ((hD (G' t) (o.aLeCard _ _ _ _ 0 0 J' U G' hc.top t (hEvalIdentity_4 ht))).2.2 (G t) (P t) (hc.patch t (hEvalIdentity_4 ht))).1.1

end ProjectiveVarieties.Hodge
