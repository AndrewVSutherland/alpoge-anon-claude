import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition

namespace Arithmetic.Hyperbolic.TensorProductMemKerTheory

open MvPolynomial

variable {k F : Type} [Field k] [CommRing F] [Algebra k F] {N : ℕ}

noncomputable def pderivInProof_2 (φ : MvPolynomial (Fin N) k →ₐ[k] F) (g : MvPolynomial (Fin N) k) :
    Fin N → F :=
  fun i => φ (pderiv i g)

end Arithmetic.Hyperbolic.TensorProductMemKerTheory
