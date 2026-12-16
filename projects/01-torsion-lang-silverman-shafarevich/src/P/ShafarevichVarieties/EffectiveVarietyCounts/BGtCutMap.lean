import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.EffectiveVarietyCounts.MvPolynomialEqAeval
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.B

theorem bGtCutMap : ConductorGenConditionEffectiveData → ComputableSizedCondition_2.CharZeroIdealCondition_2 := by
  intro o N n d a b K _ _ S I a0 b0Impl M g
  refine ⟨((o.bGt N n K I).1 d a b M).1, M.cut, fun R _ _ x f => ?_, fun v m => (g v m).imp fun _ q => ((o.bGt N n _ _).1 d a b q).1⟩
  obtain ⟨J, _, G, h, rfl⟩ := CanonicalFgSpanIffFgSpanFinsetTheory.aevalNeEval M.cut
  obtain ⟨⟨l, nlImpl⟩, R₀, _, _, x₀, hEffective_16, gt⟩ := CanonicalFgSpanIffFgSpanFinsetTheory.mvPolynomialEqAeval o.toCramerGeneratesSolutionsGlobalData o.injectiveMvPolynomial o.effectiveInProof_8 a0 b0Impl h M
  have integrableGt : BaseCondition_2 G x := ⟨⟨fun z => nlImpl ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans (congrFun z l))), f.1⟩, f.2⟩
  obtain ⟨e⟩ := (o.effectiveInProof N d K R₀ J G x₀ h hEffective_16).2.2.1 R x integrableGt
  exact CanonicalFgSpanIffFgSpanFinsetTheory.algebraicIndependentEqZero o.sub e gt (o.effectiveInProof N d K R J G x h integrableGt).2.1
end ProjectiveVarieties.C
