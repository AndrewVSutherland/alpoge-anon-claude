import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Matrix

private theorem submatrixEqMul_2 {m N s : ℕ} (e₀ : Matrix (Fin m) (Fin m) ℚ) (U : Matrix (Fin m) (Fin N) ℚ)
    (I : Fin s → Fin m) (i : Fin s) : (e₀.submatrix I id * U) i = (e₀ * U) (I i) :=
  rfl

theorem submatrixInProof_6 : NumberFieldGermCondition_9 := by
  intro argumentInProof_10 F _ _ 𝒢 ι m N n M Λ ξ f u y U e₀ hM submatrixInProof_9 hy truncCarrier padicNormInProof s I
  exact argumentInProof_10 F 𝒢 ι (Fin N) (Fin m) n M s Λ ξ f u y U (e₀.submatrix I id) hM submatrixInProof_9 hy truncCarrier
    (fun w i => by rw [submatrixEqMul_2]; exact padicNormInProof w (I i))

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
