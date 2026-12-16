import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Arithmetic.V.SharpForm

namespace CharZeroGermCondition_8

theorem hcoordHderivMem (injectiveAlgebraMap_25 : CharZeroGermCondition) {F₀ : Type} [Field F₀] [CharZero F₀] (𝒢 : Germ F₀) {a X L : ℕ}
    (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) {f : 𝒢.K} (hf : 𝒢.CoeffEvalCondition X L f) (i : Fin 𝒢.s) : 𝒢.D i f ∈ 𝒢.z.A := by
  obtain ⟨-, hcoord, -, -, -, hderiv, -⟩ := injectiveAlgebraMap_25 F₀ 𝒢 a X L
  have hX : 2 ≤ X := hR.2.2.1
  exact (hderiv f (𝒢.D i) hR hf fun k => (hcoord hX).1.2 i k).1

end CharZeroGermCondition_8

open CharZeroGermCondition_8 in
theorem germMatrix : CharZeroGermCondition_8 := by
  intro injectiveAlgebraMap_25 F₀ F _ _ _ _ 𝒢 𝒢' ε a X L ι g hR hg
  refine ⟨fun l => (ε.val (g l) (hg l).1).2, ?_⟩
  ext i l
  simp only [Germ.mvPolynomialIffEval, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  rw [(ε.deriv (g l)).1 i]
  exact (ε.val _ (hcoordHderivMem injectiveAlgebraMap_25 𝒢 hR (hg l) i)).2

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
