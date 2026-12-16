import P.ArithmeticMiyaokaYau.NodalCharts.IsModel

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open AlgebraicGeometry NumberField

def GlobalModel : Prop := ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.genus ∧ IsStable C f i

end Arithmetic.Parshin.SchemeSetting
