import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb

namespace Arithmetic.AllDegreesForm.KeepKeepData
open E

def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExponentTheory.maxInProof_5 n * 530) ^ 2
def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
def constantFamilyComparisonConstant_3 (n a k : ℕ) : ℕ := constantFamilyComparisonConstant n (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
def towerConstantsMax (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (RationalAbc.towerConstantsSize_2 a a n k) + 1) * RationalAbc.towerConstantsSize_2 a a n k
theorem injectiveInProof_214 : Function.Injective maxConstantFamily :=
  (strictMono_nat_of_lt_succ fun n => by
    have h : E.WidthExponentTheory.maxInProof_5 n * 530 ≤ E.WidthExponentTheory.maxInProof_5 (n + 1) * 530 := by
      unfold E.WidthExponentTheory.maxInProof_5 maxInProof_2
      omega
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h 2)
      (pow_pos (by unfold E.WidthExponentTheory.maxInProof_5; omega) 2)).injective

end Arithmetic.AllDegreesForm.KeepKeepData

noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open NumberField Module

def existsLogCard (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  max (C * (1 + Real.log (finrank ℚ F)) ^ E) (logFinrank_4 (Function.invFun maxConstantFamily E) F)

theorem logIff {n C : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} : existsLogCard (maxConstantFamily n) C F ≤ J ↔
    C * (1 + Real.log (finrank ℚ F)) ^ maxConstantFamily n ≤ J ∧ logFinrank_4 n F ≤ J := by
  rw [existsLogCard, Function.leftInverse_invFun injectiveInProof_214 n, max_le_iff]

def CardCondition_10 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinDecDepRulesData) (J : ℝ), T.ArithmeticBoundConditionCondition → RulesCondition T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → existsLogCard E (B T.k) F ≤ J → NormFinrankPrimeCondition_3 F T (B T.k) J

end Arithmetic.AllDegreesForm.KeepKeepData
