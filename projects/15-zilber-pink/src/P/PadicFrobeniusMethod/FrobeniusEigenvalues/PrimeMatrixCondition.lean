import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RootSetOne
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff Eqv natDegreeBound)
open ToMonoidHomUnderTheory (affineHeightIdeal)
open Top (dualNumber)
def MatrixSubringCondition_33 : Prop := ∀ n, PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 n) (PureShimuraBounds.Y.mvPolynomialInProof_3 3) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ (δ : FlipCondition n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : FlipCondition n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ AevalCondition_10 (rtImpl δ) P
def PrimeMatrixCondition_18 : Prop := FiniteDimensionalSubmoduleMatrix → ElimMatrixCondition → MeasurableConditionSubsemiringDep → MatrixSubringCondition_33
def PrimeMatrixCondition_13 : Prop := ∀ (n r : ℕ) [Fact r.Prime], PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt (PureShimuraBounds.Y.subringInProof_5 r)) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ (ζ : FlipCondition n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
end PureShimura.SpecialPointFrobenius
