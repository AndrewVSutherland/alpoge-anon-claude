import P.ResidueGeometry.PrimeErrorTerms.PowBoundAddBoundLamSqLeData
import P.GaussianGeometryMethod.UltralimitSequences.SubgroupEquivBoxPminData
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.SubgroupEquivBoxPminData
import P.AbcPolynomialMethod.GeneralPosition.TightDep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

def eNNRealIdentity {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → submoduleInProof_16) : τ → submoduleInProof_16 :=
  fun β ω => φ (fun α => Z α ω) β
def topBot {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def SubmoduleLiftCondition {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'

end Arithmetic.E.RuleSystemTransfer
