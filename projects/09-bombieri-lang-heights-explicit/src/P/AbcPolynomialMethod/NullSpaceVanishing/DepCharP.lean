import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def C2Impl : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], arithmeticConstantTuple_2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : idealMvPowerSeries K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticConstantTuple_2 d n M) →
        Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) (valuationLtOne_2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval z (Ξ l)) (valuationLtOne_2 T) θ'

def MatrixIntermediateFieldCondition_3 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → arithmeticConstantTuple_4 l M ≤ arithmeticConstantTuple_4 l' M') ∧
  ∀ l M, arithmeticConstantTuple_4 l M ≤ (8 * M + 8) ^ (3 ^ l)

end Arithmetic.ConstantTuple
