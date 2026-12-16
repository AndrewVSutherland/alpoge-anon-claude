import P.ArithmeticHyperbolicity.ModelsAndBlowups.DominatesCons
import P.ArithmeticHyperbolicity.ModelsAndBlowups.MonicEqBoundedDegree

namespace Arithmetic.Hyperbolic

theorem dominatesCons : AlgebraicIndependentDominates := by
  intro k K _ _ _ n j ξ w hξ
  constructor
  · exact LeTotalDegreeMonicTheory.monicEqBoundedDegree ξ w hξ
  · rintro ⟨Q, hQ, -, hw, hb⟩
    exact LeTotalDegreeMonicTheory.dominatesCons_2 ξ w Q hQ hw hb

end Arithmetic.Hyperbolic
