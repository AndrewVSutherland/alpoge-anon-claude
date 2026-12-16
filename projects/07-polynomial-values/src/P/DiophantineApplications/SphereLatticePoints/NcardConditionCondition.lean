module
public import P.DiophantineApplications.SphereLatticePoints.UnivGcdCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

def NcardCondition (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (B : ℕ) (e z : Fin 4 → ℤ), 1 ≤ B → univGcd e = 1 →
  arithmeticInProof_14 e ≤ B → arithmeticInProof_14 z ≤ B →
    ({y : Fin 4 → ℤ | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
      arithmeticInProof_14 (univGcd_2 y) ≤ arithmeticInProof_14 e ∧ arithmeticInProof_14 (univGcd_2 (z - y)) ≤ arithmeticInProof_14 e}.ncard : ℝ) ≤
      C ε * (B : ℝ) ^ ε

def ArithmeticCondition_107 (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  ballDetIdentity 4 n a ≤ K ε * (n : ℝ) ^ ε * arithmeticInProof_42 4 n a ^ 2

def ArithmeticCondition_115 : Prop := ∀ (d : ℕ) (m : ℤ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), arithmeticInProof_14 x₁ = m → arithmeticInProof_14 x₂ = m →
  arithmeticInProof_14 x₃ = m → arithmeticInProof_14 x₄ = m → x₁ + x₂ = x₃ + x₄ →
    (x₁ + x₂) ⬝ᵥ (x₁ - x₃) = 0 ∧ (x₁ + x₂) ⬝ᵥ (x₁ - x₄) = 0 ∧ (x₁ - x₃) ⬝ᵥ (x₁ - x₄) = 0

def UnivGcdCondition_8 : Prop := ∀ (d : ℕ) (x y : Fin d → ℤ),
  0 ≤ univGcd x ∧ (∀ i, univGcd x ∣ x i) ∧ (x ≠ 0 → 0 < univGcd x ∧ univGcd (univGcd_2 x) = 1) ∧
    x = univGcd x • univGcd_2 x ∧ arithmeticInProof_14 (univGcd_2 (-x)) = arithmeticInProof_14 (univGcd_2 x) ∧
    (x ⬝ᵥ y = 0 ↔ univGcd_2 x ⬝ᵥ y = 0 ∨ x = 0) ∧ arithmeticInProof_14 (univGcd_2 x) ≤ arithmeticInProof_14 x

def MatrixCastAddCondition : Prop := ∀ (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (K : ℝ)
  (a : (Fin d → ℤ) → ℂ),
  (∀ p ∈ piFinsetIcc_2 d n, ∀ q ∈ piFinsetIcc_2 d n, ({submoduleInProof_2 : (Fin d → ℤ) × (Fin d → ℤ) |
    submoduleInProof_2.1 ∈ piFinsetIcc_2 d n ∧ submoduleInProof_2.2 ∈ piFinsetIcc_2 d n ∧ R p q submoduleInProof_2.1 submoduleInProof_2.2}.ncard : ℝ) ≤ K) →
  (∀ r ∈ piFinsetIcc_2 d n, ∀ s ∈ piFinsetIcc_2 d n, ({natDegreeEqEval : (Fin d → ℤ) × (Fin d → ℤ) |
    natDegreeEqEval.1 ∈ piFinsetIcc_2 d n ∧ natDegreeEqEval.2 ∈ piFinsetIcc_2 d n ∧ R natDegreeEqEval.1 natDegreeEqEval.2 r s}.ncard : ℝ) ≤ K) →
  arithmeticInProof_49 d n R a ≤ K * arithmeticInProof_42 d n a ^ 2

def ArithmeticCondition_70 : Prop := ∀ (d n : ℕ) (R S : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
  (a : (Fin d → ℤ) → ℂ),
  ((∀ x₁ x₂ x₃ x₄, R x₁ x₂ x₃ x₄ → S x₁ x₂ x₃ x₄) → arithmeticInProof_49 d n R a ≤ arithmeticInProof_49 d n S a) ∧
  arithmeticInProof_49 d n (fun x₁ x₂ x₃ x₄ => R x₁ x₂ x₃ x₄ ∨ S x₁ x₂ x₃ x₄) a ≤ arithmeticInProof_49 d n R a + arithmeticInProof_49 d n S a ∧
  arithmeticInProof_49 d n (fun x₁ x₂ x₃ x₄ => R x₁ x₃ x₂ x₄) a = arithmeticInProof_49 d n R a

def SubalgebraIsIntegrallyClosed : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  arithmeticInProof_49 d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) a ≤
    3 * arithmeticInProof_42 d n a ^ 2

def ForAllDataPlaceCondition : Prop := ∀ (d : ℕ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), x₁ + x₂ = x₃ + x₄ →
  (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄) ∨ UnivGcdCondition_5 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄) ∨
    UnivGcdCondition_5 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄) ∨ UnivGcdCondition_5 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)

def NcardConditionCondition : Prop := ∀ C : ℝ → ℝ, NcardCondition C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  arithmeticInProof_49 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ UnivGcdCondition_5 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * arithmeticInProof_42 4 n a ^ 2

def NcardConditionCondition_2 : Prop := ∀ C : ℝ → ℝ, NcardCondition C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  arithmeticInProof_49 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ UnivGcdCondition_5 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * arithmeticInProof_42 4 n a ^ 2

def NcardConditionCondition_3 : Prop := ∀ C : ℝ → ℝ, NcardCondition C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ),
  1 ≤ n → arithmeticInProof_49 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ UnivGcdCondition_5 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * arithmeticInProof_42 4 n a ^ 2

end Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3
