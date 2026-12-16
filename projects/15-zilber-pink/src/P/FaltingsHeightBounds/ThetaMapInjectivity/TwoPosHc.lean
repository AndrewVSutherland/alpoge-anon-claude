module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition8

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem twoPosHc : ArithmeticAbelianHeightsCondition_307 := by
  intro hRootInProof_8 g
  refine ⟨2, two_pos, fun M hM factorialInProof_9 τ hτ leOfDvd_2 => ?_⟩
  obtain ⟨c', -, hc'⟩ :=
    hRootInProof_8 g 2 M τ (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) le_rfl hM factorialInProof_9 hτ
  exact hc' (congrFun leOfDvd_2 c')

end Arithmetic.AbelianHeights
