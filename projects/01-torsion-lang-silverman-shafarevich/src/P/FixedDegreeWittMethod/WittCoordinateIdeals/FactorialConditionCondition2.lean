import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
  Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)

def arithmeticFixedDegree_3 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def arithmeticFixedDegree_5 (d L : ℕ) : ℕ := existsLogCard d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def finrankBound_11 (d n L : ℕ) : ℕ := factorialInProof_16 (Arithmetic.One.factorialInProof_3 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def finrankBound_23 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => existsLogCard d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ finrankBound_11 d n L * (arithmeticFixedDegree_5 d L + 1) ^ (d + 1) *
      finrankBound_23 d n s (L + arithmeticFixedDegree_3 d)

def maxFinrankBound (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ finrankBound_11 d n L) (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d))

def ArithmeticFixedDegreeCondition_44 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (g g' : ℕ), g ≤ g' → 𝓛.CardNatAbsCondition g →
  𝓛.CardNatAbsCondition g'

def NumberFieldHeightCondition_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.CardNatAbsCondition 0 ∧ heightImpl c = 1 ∧ ∀ a, LamAevalCondition 𝓛 c a

def ArithmeticFixedDegreeCondition_8 : Prop := ∀ d b : ℕ, b ≤ existsLogCard d 3 b

def ArithmeticFixedDegreeCondition_28 : Prop := ∀ d b b' : ℕ, b ≤ b' → existsLogCard d 3 b ≤ existsLogCard d 3 b'

def ArithmeticFixedDegreeCondition_36 : Prop := ∀ d L : ℕ, (arithmeticFixedDegree_5 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d)

def NumberFieldFinrankCondition_27 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.CardNatAbsCondition (2 ^ 2 ^ L) → LamAevalCondition 𝓛 c (lmulCharpoly k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ →
  (2 ^ 2 ^ finrankBound_11 d n L : ℕ) * (heightImpl c + logFinrank (2 ^ finrankBound_11 d n L) k) ≤
    ht x₀ →
  ∃ (renameInProof_8 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c' : renameInProof_8.γ → k), renameInProof_8.s = s ∧ renameInProof_8.CardNatAbsCondition (2 ^ 2 ^ (L + arithmeticFixedDegree_3 d)) ∧
    LamAevalCondition renameInProof_8 c' (lmulCharpoly k d x₀) ∧ heightImpl c' ≤ ((arithmeticFixedDegree_5 d L + 1) ^ (d + 1) : ℕ) *
      heightImpl c

def NumberFieldFinrankCondition_162 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.CardNatAbsCondition (2 ^ 2 ^ L) → LamAevalCondition 𝓛 c (lmulCharpoly k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ →
  (finrankBound_23 d n s L : ℝ) * (heightImpl c + logFinrank (maxFinrankBound d n s L) k) ≤ ht x₀ → False

def NumberFieldLogarithmicRadical_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ ∧ Y < ht x₀

def FinrankBoundCondition_4 : Prop := ∀ r n : ℕ,
  NumberFieldFinrankCondition_214 r n (2 * finrankBound_23 r n r (r + n + 2)) (maxFinrankBound r n r (r + n + 2))

def FinrankBoundCondition_2 : Prop := ∀ d n s L : ℕ,
  finrankBound_23 d n s L ≤ 2 ^ 2 ^ (finrankBound_11 d n (L + (s + 1) * arithmeticFixedDegree_3 d) + s + 2)

def FinrankBoundCondition_3 : Prop := ∀ d n s L : ℕ, maxFinrankBound d n s L ≤ 2 ^ finrankBound_11 d n (L + s *
  arithmeticFixedDegree_3 d)

def FinrankBoundFactorialCondition : Prop := ∀ d n : ℕ, 1 ≤ d →
  finrankBound_11 d n (d + n + 2 + (d + 1) * arithmeticFixedDegree_3 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def ArithmeticFixedDegreeCondition_38 : Prop := MonotoneConditionCondition → ArithmeticFixedDegreeCondition_8
def ArithmeticFixedDegreeCondition_31 : Prop := MonotoneConditionCondition → ArithmeticFixedDegreeCondition_28
def ArithmeticFixedDegreeCondition_33 : Prop := MonotoneConditionCondition → ArithmeticFixedDegreeCondition_36
def ArithmeticFixedDegreeCondition_4 : Prop := NumberFieldLogFinrankCondition → NumberFieldCardCondition_2 → NumberFieldFinrankCondition_24 → ArithmeticFixedDegreeCondition_8 → ArithmeticFixedDegreeCondition_36 →
  ArithmeticFixedDegreeCondition_44 → NumberFieldFinrankCondition_27
def FactorialConditionCondition_15 : Prop := NumberFieldLogFinrankCondition → ArithmeticFixedDegreeCondition_8 → NumberFieldFinrankCondition_27 → (∀ d, NumberFieldHeightCondition_2 d (existsLogCard d 3)) →
  NumberFieldFinrankCondition_26 → NumberFieldFinrankCondition_162
def FactorialConditionCondition_12 : Prop := NumberFieldLogFinrankCondition → NumberFieldHeightCondition_6 → ArithmeticFixedDegreeCondition_44 → NumberFieldLogarithmicRadical_2 →
  NumberFieldFinrankCondition_162 →
  FinrankBoundCondition_4
def FactorialConditionCondition_3 : Prop := ArithmeticFixedDegreeCondition_28 → ArithmeticFixedDegreeCondition_36 → FinrankBoundCondition_2
def FactorialConditionCondition_16 : Prop := NumberFieldLogFinrankCondition → FinrankBoundCondition_4 → FinrankBoundCondition_2 → FinrankBoundCondition_3 →
  FinrankBoundFactorialCondition →
  FactorialCondition_16

end Arithmetic.FixedDegree
