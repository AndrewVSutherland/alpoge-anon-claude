import P.InvariantKernelsAndNorms.InvariantDistanceBounds.AddSubgroupDiffDifferentiableData
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ComputableGtTail
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.Top
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubmoduleMvPolynomial

set_option autoImplicit false
namespace PureShimuraBounds.LieStdTheory
open PureShimura PureShimuraBounds.SizeBounds
variable (o : AddSubgroupDiffDifferentiableData)
include o
theorem finsuppStrictBound (F : ℕ → ℕ) (g : submoduleCompletion F) : X.ValuationSubringOverCondition_3 (casesZero^[784] F) ∧ X.PrimrecPrimrecRelCondition_2 (casesZero^[784] F) ∧ X.matrixCondition_8 (casesZero^[784] F) :=
  ⟨uniformPoints_6 g (@canonicalHeights_43 (aevalEqPolynomial_2 g) o), ackBound g (@polynomialIdentityCardFactorial (aevalEqPolynomial_2 g) o), computableGtTail g (@subringInProof_304 (aevalEqPolynomial_2 g) o)⟩
theorem subfieldSubmoduleCompletion (F : ℕ → ℕ) (g : submoduleCompletion F) : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubmodule_5 (casesZero^[784] F) := MvPolynomialContainsSpecialLinear.topSubmoduleCompletion g (@mulIdentityCanonicalHeights (aevalEqPolynomial_2 g) o)
theorem subfieldInProof_21 (F : ℕ → ℕ) (g : submoduleCompletion F) : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubmodule_8 (casesZero^[784] F) := MvPolynomialContainsSpecialLinear.subfieldTop g (@constSubringCondition (aevalEqPolynomial_2 g) o)
theorem submoduleSubmoduleEquivPerm (F : ℕ → ℕ) (g : submoduleCompletion F) (e : ComplexityBounds.StarCondition_2 F) : CanonicalModels.SubalgebraAddSubgroupCondition (casesZero^[784] F) :=
  MvPolynomialContainsSpecialLinear.iterateSuccApplyTop g (@lieCanonicalHeights_3 (aevalEqPolynomial_2 g) o) (@subringCanonicalHeights_6 (aevalEqPolynomial_2 g) o) (@maxIdentitySubmoduleMatrix (aevalEqPolynomial_2 g) o) e
theorem submoduleSubmodule (totalDegreeIffEval : AlgebraicCoordinates.IdealMvPolynomialCondition_14) (derivationRatFunc_2 : AlgebraicCoordinates.CharZeroIsAlgClosedCondition_14) (equivPerm : AlgebraicCoordinates.DifferentiableOnMetricCondition_3) (evalInProof : AlgebraicCoordinates.CharZeroMvPolynomialCondition_3) (tb : W.MvPolynomialVolumeCondition) (comapIffValuation : AlgebraicCoordinates.SubringCharZeroCondition) (mulBoundInProof : AlgebraicCoordinates.IsOpenDifferentiableOnCondition_4) (S : EvenAevalIdentityValuationData) (logDetEqMax : InvariantKernel.ContainsSpecialLinearSpanCondition S)
    (aevalMemSubmodule : W.MvPolynomialAnalyticOnNhdCondition S) (F : ℕ → ℕ) (g : submoduleCompletion F) : X.submoduleInProof_61 (casesZero^[784] F) S := fun D n R c a b => by
  letI := aevalEqPolynomial_2 g
  exact (submoduleMvPolynomial_14 o.lieInProof_26 (liePolynomialIdentity o) logDetEqMax aevalMemSubmodule o.lieInProof_25 (subringLie_4 o) totalDegreeIffEval derivationRatFunc_2 equivPerm evalInProof tb comapIffValuation mulBoundInProof (lieCanonicalHeights_3 o) (subringCanonicalHeights_6 o) (maxIdentitySubmoduleMatrix o)
    (subringCanonicalHeights_5 o) (subringCanonicalHeights_3 o) (subringSubringCondition o) D n R c a b).imp fun _ h => ⟨h.1.trans (mvPolynomialLePow_3 g (by decide) R), h.2⟩
end PureShimuraBounds.LieStdTheory
