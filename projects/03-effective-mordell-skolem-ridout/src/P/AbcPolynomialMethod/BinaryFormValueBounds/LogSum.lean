module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def heightOneSpectrumValuation (r : ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l

def natAbsPrimeFactors_6 (S : Finset ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l

def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def RangeConditionSqrtCondition (n d : ℕ) (κ : ℝ) : Prop := RangeCondition n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def IsCoprimeLogCondition_2 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → optionEquivLeftEqAeval_2 F x y ≠ 0 → C * (1 + Real.log (IsOpenIsConnectedCondition F)) ≤ Real.log (maxInProof_14 x y) →
    ((d : ℝ) - κ - 2 * β) * Real.log (maxInProof_14 x y) < heightOneSpectrumValuation (n - 1) (optionEquivLeftEqAeval_2 F x y)

def MvPolynomialCondition_27 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, RangeConditionSqrtCondition n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → IsCoprimeLogCondition_2 n d κ β C F

def MvPolynomialCondition_17 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, RangeConditionSqrtCondition n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → IsCoprimeLogCondition_2 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ComputableCondition_88 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ MvPolynomialCondition_17 fun n d t => C (n, d, t)

def PrimeIsCoprimeCondition_2 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → optionEquivLeftEqAeval_2 F x y ≠ 0 →
    C * (1 + Real.log (IsOpenIsConnectedCondition F)) ≤ Real.log (maxInProof_14 x y) →
      ((d : ℝ) - κ - 2 * β) * Real.log (maxInProof_14 x y) < natAbsPrimeFactors_6 S (optionEquivLeftEqAeval_2 F x y) + ((n - 1 : ℕ) : ℝ) * logSum S

def MvPolynomialCondition_32 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, RangeConditionSqrtCondition n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → PrimeIsCoprimeCondition_2 n d κ β C F

def MvPolynomialCondition_15 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, RangeConditionSqrtCondition n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → PrimeIsCoprimeCondition_2 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ComputableCondition_147 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ MvPolynomialCondition_15 fun n d t => C (n, d, t)

def PrimeIsCoprimeCondition_3 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → optionEquivLeftEqAeval_2 F x y ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ (optionEquivLeftEqAeval_2 F x y).natAbs → l ∈ S) →
      Real.log (maxInProof_14 x y) < C * (1 + Real.log (IsOpenIsConnectedCondition F)) ∨
        ((d : ℝ) - κ - 2 * β) * Real.log (maxInProof_14 x y) < ((n - 1 : ℕ) : ℝ) * logSum S

def MvPolynomialCondition_33 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, RangeConditionSqrtCondition n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → PrimeIsCoprimeCondition_3 n d κ β C F

def MvPolynomialCondition_14 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, RangeConditionSqrtCondition n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → PrimeIsCoprimeCondition_3 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ComputableCondition_66 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ MvPolynomialCondition_14 fun n d t => C (n, d, t)

def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def RidoutBoundCondition : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RidoutBound d ε C

def RidoutWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)

def ComputableRidoutWithCondition : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RidoutWith fun d t => C (d, t)

def CoprimeLogCondition_3 (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → C ≤ Real.log c →
    (c : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 / (3 - Real.sqrt 6) + ε)

def ArithmeticRothCondition_19 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, CoprimeLogCondition_3 ε C

def ArithmeticRothCondition_17 (C : ℕ → ℕ) : Prop := ∀ t : ℕ, CoprimeLogCondition_3 (1 / ((t : ℝ) + 1)) (C t)


theorem addLeSub_8 : RangeConditionSqrtCondition 2 3 (5 / 2) ∧ 2 * (1 / ((19 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) := by
  refine ⟨Or.inr ⟨rfl, ?_⟩, by norm_num⟩
  rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem mvPolynomialIdentity_270 :
    (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (1 : ℤ) 2 ∧ optionEquivLeftEqAeval_2 (X 0 * X 1 * (X 0 + X 1)) 1 2 = 6 := by
  refine ⟨((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)), isCoprime_one_left, ?_⟩
  norm_num [optionEquivLeftEqAeval_2]

end Arithmetic.Roth
