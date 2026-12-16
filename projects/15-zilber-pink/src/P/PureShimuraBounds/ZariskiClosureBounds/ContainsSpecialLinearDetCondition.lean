import P.PureShimuraBounds.EffectiveWitnesses.SubringConditionMvPolynomial
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Subgroup
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MtPass
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.InjEqOfEvalEqZeroOfNotIsUnitSub
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open Matrix PureShimura PureShimura.PadicFrobenius PureShimuraBounds.ValInvImpTheory
open PureShimura.PadicFrobenius.B (U)
def ContainsSpecialLinearAIdentity : Prop := ∀ R (a : ℂ), ContainsSpecialLinearImpl R → IsAlgebraicSubringCondition R a → ∃ c ≤ A 9 R, valuationLePow (PadicEtaleCharts.GMemOfEqOfMemTheory.aIdentity_62 (a := a)) c
def NumberFieldSubmoduleCondition_6 : Prop := ∀ R (a : ℂ), ContainsSpecialLinearImpl R → IsAlgebraicSubringCondition R a → ∃ c ≤ A 9 R, valuationLePow (B.existsPrimeLoc (a := a)) c
def ContainsSpecialLinearMulIdentity : Prop := ∀ R (a b : ℂ), ContainsSpecialLinearImpl R → IsAlgebraicSubringCondition R a → IsAlgebraicSubringCondition R b → ∃ z : ℂ, IsAlgebraicSubringCondition (A 9 R) z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ a = a ∧ σ b = b
def SubalgebraSubmoduleMatrixCondition : Prop := ∀ R (a : ℂ), IsAlgebraicSubringCondition R a → ∀ σ : ℂ ≃+* ℂ, SpecialPointFrobenius.submoduleMatrix_2 (.adjoin ℚ {a}) (σ ^ R.factorial)
def ContainsSpecialLinearDetCondition : Prop := ∀ R n (P : FlipCondition n ℂ), ContainsSpecialLinearImpl R → n ≤ R → (∀ i j, IsAlgebraicSubringCondition R (P i j)) → IsAlgebraicSubringCondition (A 9 R) P.det⁻¹ ∧ ∀ i j, IsAlgebraicSubringCondition (A 9 R) (P⁻¹ i j)

end PureShimuraBounds.EffectiveWitnesses
