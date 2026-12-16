module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition
public import P.DiophantineApplications.SphereLatticePoints.Tangent
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.Pair
open Arithmetic.IntegerPointCounting.SequenceDividesTheory MvPolynomial

def univGcd_3 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    arithmeticInProof_14 (univGcd_2 y) ≤ arithmeticInProof_14 e ∧ arithmeticInProof_14 (univGcd_2 (z - y)) ≤ arithmeticInProof_14 e}

def univGcd_5 (e Y : Fin 4 → ℤ) : ℤ := Finset.univ.gcd fun p : Fin 4 × Fin 4 => e p.1 * Y p.2 - e p.2 * Y p.1

def factorialInProof_8 (ε : ℝ) : ℝ := (1 + 2 / ε) ^ (2 : ℝ) ^ (1 / ε)

def DivisorsCardCondition_2 : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ factorialInProof_8 ε * (N : ℝ) ^ ε

def MatrixLeadCondition : Prop := ∀ e Y : Fin 4 → ℤ, univGcd e = 1 → e ⬝ᵥ Y = 0 → Y ≠ 0 →
  0 < univGcd_5 e Y ∧ ∃ (s : ℤ) (y₁ : Fin 4 → ℤ), Y = s • e + univGcd_5 e Y • y₁ ∧ |s| ≤ univGcd_5 e Y ∧
    ∀ j, |y₁ j| ≤ |Y j| + |e j|

def UnivGcdCondition_24 : Prop := ∀ e z y : Fin 4 → ℤ, univGcd e = 1 → y ∈ univGcd_3 e z →
  0 < univGcd_5 e (z - (2 : ℤ) • y) ∧ univGcd_5 e (z - (2 : ℤ) • y) ∣ arithmeticInProof_14 z

def UnivGcdCondition_15 : Prop := ∀ (e Y u v : Fin 4 → ℤ) (g : ℤ), e ⬝ᵥ Y = 0 → e ⬝ᵥ u = 0 → e ⬝ᵥ v = 0 → Y ⬝ᵥ u = 0 →
  Y ⬝ᵥ v = 0 → (∃ i j, u i * v j ≠ u j * v i) → (∀ i j, univGcd_5 e Y * g ∣ 4 * (u i * v j - u j * v i)) →
    g ^ 2 * arithmeticInProof_14 e * arithmeticInProof_14 Y ≤ 16 * (arithmeticInProof_14 u * arithmeticInProof_14 v - (u ⬝ᵥ v) ^ 2)

def UnivGcdPrimeCondition : Prop := ∀ (e e' w₁ w₂ v₁ v₂ : Fin 4 → ℤ) (g c α₁ α₂ β₁ β₂ : ℤ), univGcd e = 1 → g ≠ 0 →
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → (α₁ = 0 ∨ padicValInt q g ≤ padicValInt q α₁) ∧
    (α₂ = 0 ∨ padicValInt q g ≤ padicValInt q α₂)) →
  (2 : ℤ) • (α₁ • e' + g • w₁) = β₁ • e + c • v₁ → (2 : ℤ) • (α₂ • e' + g • w₂) = β₂ • e + c • v₂ →
    ∀ i j, c * g ∣ 4 * ((α₁ * e' i + g * w₁ i) * (α₂ * e' j + g * w₂ j) -
      (α₁ * e' j + g * w₁ j) * (α₂ * e' i + g * w₂ i))

def OpensIsAffineOpenCondition_2 : Prop := ∀ (B : ℕ) (δ : ℝ), 0 < δ → 1 ≤ B → ∃ (N : ℕ) (cell : (Fin 4 → ℤ) → Fin N),
  (N : ℝ) ≤ (Real.logb 2 B + 2) * (8 * Real.exp (δ * Real.log B) + 2) ^ 4 ∧ ∀ y y' : Fin 4 → ℤ, y ≠ 0 → y' ≠ 0 →
    arithmeticInProof_14 y ≤ B → arithmeticInProof_14 y' ≤ B → cell y = cell y' →
      ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ arithmeticInProof_14 y

def MvPolynomialTotalDegreeCondition_59 : Prop := ∀ D : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℝ, ∀ (e z : Fin 4 → ℤ) (j₁ j₂ m : Fin 4)
  (G : MvPolynomial (Fin 2) ℚ), z ≠ 0 → e m ≠ 0 → j₁ ≠ j₂ → m ≠ j₁ → m ≠ j₂ → G ≠ 0 → G.totalDegree ≤ D →
    ({y : Fin 4 → ℤ | e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧ eval ![(y j₁ : ℚ), y j₂] G = 0}.ncard : ℝ) ≤
      K * (arithmeticInProof_14 z : ℝ) ^ ε

def UnivGcdExpCondition : Prop := ∀ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ (e z : Fin 4 → ℤ) (c : ℤ) (S : Finset (Fin 4 → ℤ)),
  univGcd e = 1 → arithmeticInProof_14 e ≤ B → arithmeticInProof_14 z ≤ B → (∀ y ∈ S, y ∈ univGcd_3 e z ∧ univGcd_5 e (z - (2 : ℤ) • y) = c) →
    (∀ y ∈ S, ∀ y' ∈ S, ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ arithmeticInProof_14 y) →
      (S.card : ℝ) ≤ Real.exp (δ * Real.log B)

def NcardConditionCondition_18 : Prop := MatrixLeadCondition → UnivGcdCondition_24
def NcardConditionCondition_15 : Prop := MvPolynomialParCondition_3 → MvPolynomialTotalDegreeCondition_59 → MatrixLeadCondition → UnivGcdCondition_15 → UnivGcdPrimeCondition → UnivGcdExpCondition
def NcardConditionCondition_17 : Prop := OpensIsAffineOpenCondition_2 → DivisorsCardCondition_2 → UnivGcdCondition_24 → UnivGcdExpCondition → ∃ C : ℝ → ℝ, arithmeticAbelianHeights_3.NcardCondition C

theorem existsNcardCondition (frames : MvPolynomialParCondition_3) (fieldEqCorollaries : MvPolynomialTotalDegreeCondition_59) (divisors : DivisorsCardCondition_2)
    (decomposition : MatrixLeadCondition) (wedge : UnivGcdCondition_15) (decompositionInProof : UnivGcdPrimeCondition) (cells : OpensIsAffineOpenCondition_2)
    (content : NcardConditionCondition_18) (evalEqMul_2 : NcardConditionCondition_15) (pair : NcardConditionCondition_17) : ∃ C : ℝ → ℝ, arithmeticAbelianHeights_3.NcardCondition C :=
  pair cells divisors (content decomposition) (evalEqMul_2 frames fieldEqCorollaries decomposition wedge decompositionInProof)

end Arithmetic.IntegerPointCounting.Pair
