module
public import P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

lemma unfoldFinsuppLe {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : submoduleInProof_3) : idealEqLog D' w ≤ idealEqLog D w := by
  unfold idealEqLog
  refine Finset.sum_le_sum fun e _ => ?_
  have hD : (0 : ℝ) < D := by exact_mod_cast h0
  have hDD : (D : ℝ) ≤ D' := by exact_mod_cast h
  dsimp only
  gcongr
  · norm_num
lemma ConstVarSaturationData.normLeSingle {D D' i : ℕ} {p : AddMonoidAlgebraData} {I : Prop} {g : addMonoidAlgebra → submoduleInProof_3} (H : ConstVarSaturationData D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    ConstVarSaturationData D' i p I g :=
  ⟨H.epImpl, H.sum, H.small, H.pole, H.div, fun s => (unfoldFinsuppLe h0 h _).trans (H.norm s)⟩

end
end ArithmeticProofFramework.DyadicCycleBound
