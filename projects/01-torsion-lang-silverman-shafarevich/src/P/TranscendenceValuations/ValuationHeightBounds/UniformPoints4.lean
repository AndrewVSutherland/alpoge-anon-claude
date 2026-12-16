import P.TranscendenceValuations.ValuationHeightBounds.OverAlgebraicClosure
import P.TranscendenceValuations.ValuationHeightBounds.Fin
set_option autoImplicit false
namespace UniformPoints.ValueGroupValuationLeOneIffTheory

theorem uniformPoints_18 : UniformPoints.MvPolynomialCoeffCondition_3 := by
  intro k K _ _ _ _ fg ι _ _ _ _ τ y h F
  obtain ⟨a1, a2⟩ := isUnitEqAeval_2 fg h F (UniformPoints.dNotMemAdjoin k y F) rfl
  exact ⟨a1, a2.trans ⟨fun ⟨c, c0, P, p, e⟩ => ⟨_, c, c0, P, ⟨p, rfl⟩, e⟩, fun ⟨_, c, c0, P, p, e⟩ => ⟨c, c0, P, p.1, e⟩⟩⟩

end UniformPoints.ValueGroupValuationLeOneIffTheory
