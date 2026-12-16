import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.C

open MvPolynomial
open DimFinrankCondition_2 (aevalLeMul)

noncomputable section

def IsAlgClosedCondition_2 : Prop :=
  ∀ (n : ℕ) (mvPolynomialInProof : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic mvPolynomialInProof z → z ∈ mvPolynomialInProof) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) mvPolynomialInProof →ₐ[mvPolynomialInProof] ℂ))).IsPrime ∧
    UnlikelyIntersections.trdegMvPolynomial (Ideal.map (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) mvPolynomialInProof →ₐ[mvPolynomialInProof] ℂ))) = aevalLeMul mvPolynomialInProof ξ

end

end ModularOptimalSubvarieties.C
