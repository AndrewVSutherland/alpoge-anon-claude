module
public import P.DiophantineApplications.SphereLatticePoints.LiftCardConditionCondition
public import P.DiophantineApplications.SphereLatticePoints.PolynomialNatDegreeCondition
public import P.DiophantineApplications.SphereLatticePoints.DivisorsCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory

def PrimeCardCondition (K : ℕ → ℕ) : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ (m : ℤ) (T : Finset (Fin 3 → ℤ)),
  (∀ y ∈ T, (∀ i, 3 * |y i| ≤ s) ∧ arithmeticInProof_159 s (y 0) (y 1) (y 2) = m ∧
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ s ∧ ∀ i, (p : ℤ) ∣ y i)) →
      (T.card : ℝ) ≤ K n * (s : ℝ) ^ (1 / (n + 1) : ℝ)

def FactorialCondition_24 : Prop := ∀ K : ℕ → ℕ, PrimeCardCondition K →
  CardCondition_52 fun n => 8 * factorialInProof_8 n * K (2 * n + 1)

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
