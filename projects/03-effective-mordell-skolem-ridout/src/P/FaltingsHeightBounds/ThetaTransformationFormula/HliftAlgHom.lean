module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Filter Topology

theorem hliftAlgHom : ArithmeticAbelianHeightsCondition_262 := by
  intro discrInProof_4 argumentInProof_6 B A _ _ _ _ _ _ _ _ ι hι h hh y₀
  obtain ⟨u, hu, hlift⟩ := discrInProof_4 B A ι hι h hh
  obtain ⟨y, hyuImpl, hy⟩ := argumentInProof_6 B u hu y₀
  choose x hxh hx using fun n => hlift (y n) (hyuImpl n)
  refine ⟨x, hxh, fun b => ?_⟩
  have hxy : ∀ n, x n (ι b) = y n b := fun n => by
    rw [← AlgHom.comp_apply, hx n]
  simpa only [hxy] using hy b

end Arithmetic.AbelianHeights
