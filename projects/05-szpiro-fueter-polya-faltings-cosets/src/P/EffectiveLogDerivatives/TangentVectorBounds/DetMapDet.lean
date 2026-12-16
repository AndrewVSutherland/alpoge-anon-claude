module
public import P.EffectiveLogDerivatives.TangentVectorBounds.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open MvPolynomial

namespace MapDetAlgHomTheory

theorem aevalEqMatrix {τ ν L : Type} [Fintype ν] [DecidableEq ν] [CommRing L] (w : τ → L)
    (p : ν → ν → MvPolynomial τ ℤ) :
    aeval w (Matrix.of p).det = (Matrix.of fun i j => aeval w (p i j)).det := by
  rw [AlgHom.map_det]
  rfl

end MapDetAlgHomTheory

theorem detInProof_3 : MvPolynomialSpecialisesCondition_3 := by
  intro σ ν K F _ _ _ _ _ ρ x' x hx hdetImpl h0
  apply hdetImpl
  rw [← MapDetAlgHomTheory.aevalEqMatrix] at h0 ⊢
  exact hx _ h0

end Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
