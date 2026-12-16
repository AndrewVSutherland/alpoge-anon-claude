import P.TranscendenceValuations.ProjectiveEndomorphisms.ValueGroupDegree
import P.TranscendenceValuations.ProjectiveEndomorphisms.LengthSingletonLengthAppend
import P.TranscendenceValuations.ProjectiveEndomorphisms.ExistsCardGen
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DynamicalSmallPoints.ContainsSpecialLinearImpl
open ProjectiveDynamics MvPolynomial Module ValuationHeightToolkit
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem existsCardGen (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, aevalInProof_3 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* submoduleInProof_10 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, Bd O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → Bd O N (T g) 1) ∧
        1 ≤ O.valuation (evalEqDerivation fun a => T (x a / x c)).det ^ j * O.valuation (aevalInProof_3 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) :=
  CardToMultisetToFinsuppTheory.existsCardGen hy hD S₀ hS N j hj x hx

end
end DynamicalSmallPoints.ContainsSpecialLinearImpl
