import P.GaussianGeometryMethod.UltralimitSequences.ResPrimes
import P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial
import P.GaussianGeometryEstimates.Ultralimits.FilterLeFin

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ]

structure BaseRedAlgebraMapOnFunData (Z : σ → submoduleInProof_16) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  g : Fin k → subgroupEquiv
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, subalgebraMvPolynomial (submoduleInProof_21 (g v) Z) (submoduleInProof_42 Z α γ 1 (N v)) π'
  E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k
  existsIsUnitFactorial : ∀ v, E.existsIsUnitFactorial v = PrimesMassTheory.existsIdealMvPolynomial (N v)
  lab : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace BaseRedAlgebraMapOnFunData
variable {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π')
def ringHomBound (s : ℤ × ℤ) : A.M.F := F.E.ringHomBound (atTopElim s)
def SubringLamCondition (_F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def supportLeUniv (_F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end BaseRedAlgebraMapOnFunData
end Arithmetic.E.PminBigOperatorsTheory
