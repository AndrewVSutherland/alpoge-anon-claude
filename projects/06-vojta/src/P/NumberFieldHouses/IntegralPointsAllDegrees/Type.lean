import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraicNumbers
import P.NumberFieldHouses.IntegralPointsAllDegrees.Sized

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField MvPolynomial IntermediateField Module PlaneModel IsDedekindDomain

def Type' (G : MvPolynomial (Fin 2) AlgebraicNumbers) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ Genus Ω g ∧
      {v : Place Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

def SiegelImpl : Prop := ∀ (d δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), finrank ℚ K = d → G.totalDegree ≤ δ → Type' (map i G) g n →
    2 < 2 * g + n → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      AbcStatement.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) *
          (1 + H + Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

def MvPolynomialSizedCondition_5 : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), SizedImpl f δ H →
  Type' (map (Int.castRingHom AlgebraicNumbers) f) g n → 0 < g → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ indicatorIdentity_2 δ H

end Arithmetic.IntegralPoints
