import P.BombieriLangHeights.ExplicitHeights.ComputableLiftArithmeticCondition
import P.BombieriLangHeights.ExplicitHeights.MulGt

noncomputable section
namespace Arithmetic.ExplicitHeights

theorem univCondition_2 : UnivCondition_2 := fun _ _ _ _ _ =>
  ⟨UnivCondition_2.mulGt_64, UnivCondition_2.mulGt_39⟩

end Arithmetic.ExplicitHeights
