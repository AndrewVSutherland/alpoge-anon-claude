module
public import P.EffectiveHeightBounds.PrimrecPolynomials.IsPoint

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

def MvPolynomialAevalCondition_34 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (K : Type) [Field K]
    (f : MvPolynomial ι K),
    (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
      aeval x V.Δ ≠ 0 → aeval x f = 0) →
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))

def MvPolynomialPrimeCondition_16 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (G : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ),
    ∃ T p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p]
      (f : MvPolynomial ι K),
      (∃ s : ℕ, map (Int.castRingHom K) Δ ^ s * f ∈
        Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i))) →
      map (Int.castRingHom K) Δ ^ T * f ∈
        Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i))

def MvPolynomialPrimeCondition_18 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (G : κ → MvPolynomial ι ℤ), ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i)

def ArithmeticAbelianHeightsCondition_403 : Prop :=
  MvPolynomialAevalCondition_34 → MvPolynomialPrimeCondition_16 → MvPolynomialPrimeCondition_18 →
    PrimeCharPCondition_116

end Arithmetic.AbelianHeights
