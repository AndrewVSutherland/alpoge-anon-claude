module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.MvPolynomialPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def mvPolynomialInProof_437 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ := mvPolynomialInProof_191 d f * X 0 * X 1

def LogCondition_39 : Prop := ∀ D t : ℕ, RangeConditionSqrtCondition (logInProof_29 D t) D (2 + 2 / (3 * ((t : ℝ) + 1)))

def PolynomialNatDegreeCondition_10 : Prop :=
  ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree = d → 2 ≤ d → Irreducible (f.map (Int.castRingHom ℚ)) →
    IsHomogeneousSquarefreeCondition (d + 2) (mvPolynomialInProof_437 d f) ∧ IsOpenIsConnectedCondition (mvPolynomialInProof_437 d f) = coefficientNorm f

def PrimeLogCondition_3 : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ m x y : ℤ, m ≠ 0 → x ≠ 0 → y ≠ 0 →
    natAbsPrimeFactors_6 S (m * x * y) ≤ Real.log |(m : ℝ)| + Real.log |(x : ℝ)| + Real.log |(y : ℝ)| +
        Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ∧
      1 / (|(x : ℝ)| * |(y : ℝ)|) ≤ ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

end Arithmetic.Roth
