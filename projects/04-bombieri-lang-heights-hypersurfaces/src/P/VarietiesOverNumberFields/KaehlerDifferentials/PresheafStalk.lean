module

public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry SchemeToBaseSpecToBaseData

theorem presheafStalk_3 : ArithmeticSchemeSettingCondition_20 := by
  intro _ isWeightedHomogeneous_44 hx'UInProof_3 k _ _ V x hx c y hy
  obtain ⟨h, hgen⟩ := isWeightedHomogeneous_44 k V x hx c y hy
  refine ⟨h, fun ω ⟨T, e, a, hω⟩ => ?_⟩
  obtain ⟨s, hs⟩ := hx'UInProof_3 k V.K (V.X.presheaf.stalk x) V.dim (fun i => y (Fin.cast h.symm i))
    hgen T e a
  exact ⟨s, hω.trans hs⟩

end Arithmetic.V.SchemeSetting
