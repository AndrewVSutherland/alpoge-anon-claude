import P.NumberFieldHouses.IntegralPointsAllDegrees.Type

noncomputable section
namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField MvPolynomial Module PlaneModel IsDedekindDomain

def fieldTerm (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55

def Mordell : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ),
  G.totalDegree ≤ δ → HasLargeHeight (map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
    AbcStatement.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + fieldTerm K)

def Siegel : Prop := ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), G.totalDegree ≤ δ → Type' (map i G) g n → 2 < 2 * g + n →
    (∀ m, AbcStatement.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      AbcStatement.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + fieldTerm K)

end Arithmetic.IntegralPoints.AllDegrees
