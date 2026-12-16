import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition2

namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm

namespace ArithmeticFixedDegreeCondition_44

theorem boundedDegree {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end ArithmeticFixedDegreeCondition_44

theorem boundedDegree_36 : ArithmeticFixedDegreeCondition_44 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => ArithmeticFixedDegreeCondition_44.boundedDegree hg (h.2.1 i),
    fun i => ArithmeticFixedDegreeCondition_44.boundedDegree hg (h.2.2 i)⟩

end Arithmetic.FixedDegree
