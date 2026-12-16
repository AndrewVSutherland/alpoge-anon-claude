import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition4
import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

abbrev IhCases (r : ℕ) : Type := ArithmeticAllDegreesFormCarrier r

namespace IhCases
variable {r : ℕ}
abbrev polynomialMvPolynomial_4 : IhCases r := .inl 0
abbrev valuationEqSubring : IhCases r := .inl 1
abbrev beta : IhCases r := .inl 2
abbrev sMemEval : IhCases r := .inl 3
abbrev zeta : IhCases r := .inl 4
abbrev inlLead : IhCases r := .inl 5
abbrev sumMemSubmodule_2 : IhCases r := .inl 6
abbrev lead : IhCases r := .inl 7
abbrev inlInr_9 : IhCases r := .inl 8
abbrev inlInr_12 : IhCases r := .inl 9
abbrev zMemRange (j : Fin (r ^ 2 + 1)) : IhCases r := .inr j
end IhCases

abbrev arithmeticInProof_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def aevalAevalIdentity (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) : Pt p (Fin 5) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity p (arithmeticInProof_2 r m) K) (ρ j)

def submoduleInProof_76 (k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) : Submodule K (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  submoduleInProof_15 p K (m + 1) k (aevalAevalIdentity p K r m ρ)

def grpOver_2 (y : IhCases r) : idealMvPowerSeries K (arithmeticInProof_2 r m) := grpOver p (arithmeticInProof_2 r m) K (X y)

def aevalIdentity_29 : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  ![aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4, aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring]

def mvPolynomialWittVector_4 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  mvPolynomialInProof_33 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def wittVector_16 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity_29 p K r m) G

def wittVector_14 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ w) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4)

end

def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPolynomial_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sMemEval) / q))

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
