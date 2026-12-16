import P.EffectiveAbelianVarieties.HermiteReduction.FoundationsLemmas2
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

def siegel_2 (g M : ℕ) : Set (CharZeroDerivationRankGermData g M → ℂ) :=
  {p | ∃ τ, SiegelImpl τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • expInProof M τ}

def factorialInProof_29 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

noncomputable def mvPowerSeries_10 {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K) (b : CharZeroDerivationRankGermData g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def FactorialSiegelCondition : Prop := ∀ g M : ℕ, factorialInProof g ≤ M → 4 ∣ M → ∀ p : CharZeroDerivationRankGermData g M → ℂ, p ∈ siegel_2 g M ↔
  (∃ χ, PhaseCondition χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (systemInProof (factorialInProof_29 g M)) →
    (∀ q ∈ siegel_2 g M, eval q G = 0) → eval p G = 0

def FactorialMvPolynomialCondition_2 : Prop := ∀ g M : ℕ, factorialInProof g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ siegel_2 g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ, d.degree ≤ factorialInProof_29 g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (mvPowerSeries_10 M (ex (2 / M ^ 2))) G) = 0)

def FactorialIsPrimitiveRootCondition : Prop := ∀ g M : ℕ, factorialInProof g ≤ M → 4 ∣ M → ∀ (K : Type) [Field K] (i s : K →+* ℂ),
  (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ),
    (∀ c, ε c ^ M = 1) ∧ ∀ y : CharZeroDerivationRankGermData g M → K, i ∘ y ∈ siegel_2 g M →
      ∃ q ∈ siegel_2 g M, ∀ c, s (y c) = ε c * q (σ c)

def _root_.QExpansionSystems.System.IsCompactDomainCondition {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) → ξ ∈ K

end ExplicitAbelianVarieties
