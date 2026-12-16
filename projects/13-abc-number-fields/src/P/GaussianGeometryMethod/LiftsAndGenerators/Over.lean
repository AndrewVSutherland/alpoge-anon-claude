import P.GaussianGeometryMethod.LiftsAndGenerators.AffineHeight2
import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField
open Arithmetic.E (PrimesPminLogPminData PowBoundAddBoundLamSqLeData ContainsSpecialLinearImpl maxInProof_2 maxSubmodule)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}
structure Over (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * cfInProof A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.memOfValuationLeOne = S₀.memOfValuationLeOne ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.ratFuncSubmodule = S₀.ratFuncSubmodule ∧
      S.TrdegOverCondition = S₀.TrdegOverCondition ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'

def PrimesResCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S₀ : PrimesPminLogPminData A.d₀ n)
    (ξ : ∀ P : Nat.Primes, SubmoduleZModCarrier (p := P) (A.A₀.res P) n),
  ModelCondition A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, ModFibreTransportBotData (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : SubReadSurjReadData A n,
      Over S₀ S

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
