module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomSeparableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

def CoprimeFilterCondition : Prop :=
  ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
    Filter.Tendsto (fun X : ℕ => ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % q = a % q}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (1 / (q.totient : ℝ)))

def cardTotient (f : ℤ[X]) (z : ℕ) : ℝ := ((linearMapGt f z).card : ℝ) / (primorialInProof z).totient

def rangeCoprime (f : ℤ[X]) (l : ℕ) : ℕ :=
  {a ∈ Finset.range (l ^ 2) | (a : ℕ).Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}.card

open scoped Classical in
def rangePrime (f : ℤ[X]) (X : ℕ) : ℕ :=
  {p ∈ Finset.range (X + 1) | p.Prime ∧ Squarefree (f.eval ((p : ℕ) : ℤ))}.card

def CardTotientRangeCondition : Prop :=
  ∀ (f : ℤ[X]) (z : ℕ),
    cardTotient f z = ∏ l ∈ Finset.range (z + 1) with l.Prime, (rangeCoprime f l : ℝ) / (l ^ 2).totient

def FilterTendstoCondition_2 : Prop :=
  CoprimeFilterCondition → ∀ (f : ℤ[X]) (z : ℕ),
    Filter.Tendsto (fun X : ℕ =>
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorialInProof z ∈ linearMapGt f z}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (cardTotient f z))

def CastRingHomSeparableCondition_31 : Prop :=
  CoprimeFilterCondition → ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (heightOneSpectrumValuation_4 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ c : ℝ, Filter.Tendsto (cardTotient f) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun X : ℕ => (rangePrime f X : ℝ) * Real.log X / X) Filter.atTop (nhds c)

end Arithmetic.PolynomialAbcCorollaries
