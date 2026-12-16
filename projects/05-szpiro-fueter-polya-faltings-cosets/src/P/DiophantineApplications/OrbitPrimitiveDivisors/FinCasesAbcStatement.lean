module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.GoodReduction

@[expose] public section

namespace Corollaries

open FormMvPolynomialHomogeneousFormData

theorem finCasesAbcStatement : NumberFieldCondition_44 := by
  intro F _ _ x _
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [AbcStatement.ht, heightLogHeight_5, natDegreeLtDerivative, Height.logHeight₁_div_eq_logHeight, hx]

end Corollaries
