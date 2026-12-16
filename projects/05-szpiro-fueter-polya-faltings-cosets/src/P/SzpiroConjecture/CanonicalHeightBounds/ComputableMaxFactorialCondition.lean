module
public import P.SzpiroConjecture.CanonicalHeightBounds.CorollariesCondition
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries

open Real

def MaxCondition_3 (c : ℕ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def PrimeConditionIsOfFinAddOrder_2 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → c * logCurveHeight A B ≤ filterLimUnder P

def IsOfFinAddOrderCardCondition (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ s : Finset (ShortWeierstrassPoint A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def NaiveHeightCondition (C₀ : ℝ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortWeierstrassPoint A B,
    |filterLimUnder P - P.naiveHeight| ≤ C₀ * logCurveHeight A B

def PrimeConditionAddSubgroupCondition (C₀ : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    ∀ G : AddSubgroup (ShortWeierstrassPoint A B), G.FG → ∀ s : Finset (ShortWeierstrassPoint A B),
      (∀ P ∈ s, P ∈ G ∧ IsIntegralPoint P) → s.card ≤ C₀ ^ (1 + Module.finrank ℤ G)

def PrimeConditionIsOfFinAddOrder_3 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(negCubicDiscr A B : ℝ)| ≤ filterLimUnder P

def IsOfFinAddOrderAddOrderOfCondition (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortWeierstrassPoint A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def WeierstrassCurveIsGloballyMinimal_14 (c : ℝ) : Prop :=
  0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ limUnderAtTop_6 P

def corollariesInProof_51 : ℕ := 15

def corollariesInProof_13 : ℕ := 8

def corollariesInProof_57 : ℕ := 26 + 3 * corollariesInProof_51

def corollariesInProof_63 (K : ℕ) : ℕ := 7 * K + 160

def corollariesInProof_283 : ℕ := 41 + 160 * corollariesInProof_57

def corollariesInProof_122 : ℕ := 4 ^ corollariesInProof_283 * (4 ^ corollariesInProof_283 - 1) / 2

def rangeFactorial_15 : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (corollariesInProof_283 + 1)), ((i + 1) * (58).factorial) ^ 2

def rangeFactorial_9 : ℕ := 2 * (4 ^ (corollariesInProof_283 + 1) - 1) * rangeFactorial_15

def corollariesInProof_61 (K : ℕ) : ℕ := 2 * corollariesInProof_122 * corollariesInProof_63 K

def corollariesInProof_49 (H : ℕ) : ℕ := 7 * 9 ^ H

def corollariesInProof_121 (K : ℕ) : ℕ :=
  (corollariesInProof_49 (1 + corollariesInProof_13 * corollariesInProof_61 K) + 1) ^ 2 * (corollariesInProof_61 K + 1)

def maxRangeFactorial (K : ℕ) : ℕ := max rangeFactorial_9 (corollariesInProof_121 K)

noncomputable def jumpVojtaConst (K : ℕ) : ℝ := 1 / (maxRangeFactorial K : ℝ)

noncomputable def corollariesInProof_114 (K : ℕ) : ℝ := jumpVojtaConst K / 6

noncomputable def corollariesInProof_145 (K : ℕ) : ℝ := jumpVojtaConst K / 78

def corollariesInProof_157 : ℕ := 160 * corollariesInProof_57 + 2

def corollariesInProof_158 (K : ℕ) : ℕ := 20 * 4 ^ (corollariesInProof_157 - 1) * corollariesInProof_63 K

def maxFactorial_3 (K : ℕ) : ℕ :=
  max ((58).factorial * (2 * 4 ^ corollariesInProof_157))
    (corollariesInProof_49 (corollariesInProof_13 * corollariesInProof_158 K))

def maxFactorial_2 (K : ℕ) : ℕ :=
  2 * ((maxFactorial_3 K + 1) * (maxFactorial_3 K + 1) * (2 * 4 ^ maxFactorial_3 K)) + 1

def maxMaxFactorial (K c : ℕ) : ℕ :=
  max (4 * (c + corollariesInProof_13) * maxRangeFactorial K + 1) (maxFactorial_2 K ^ 2)

def CorollariesCondition_40 : Prop :=
  ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → PrimeConditionIsOfFinAddOrder_2 (jumpVojtaConst K)

def CorollariesCondition_197 : Prop :=
  ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → PrimeConditionIsOfFinAddOrder_3 (corollariesInProof_114 K)

def MaxFactorialCondition_2 : Prop :=
  ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → IsOfFinAddOrderAddOrderOfCondition (maxFactorial_3 K)

def MaxFactorialCondition : Prop :=
  ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → IsOfFinAddOrderCardCondition (maxFactorial_2 K)

def MaxConditionCondition_7 : Prop :=
  ∀ K c : ℕ, PrimeConditionMaxCondition (1 / 50) K → MaxCondition_3 c →
    PrimeConditionAddSubgroupCondition (maxMaxFactorial K c)

def CorollariesCondition_260 : Prop :=
  ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → WeierstrassCurveIsGloballyMinimal_14 (corollariesInProof_145 K)

def CorollariesCondition_223 : Prop := NaiveHeightCondition corollariesInProof_13

def ComputableMaxFactorialCondition : Prop :=
  Computable maxRangeFactorial ∧ Computable maxFactorial_3 ∧ Computable maxFactorial_2 ∧
    Computable₂ maxMaxFactorial

end Corollaries
