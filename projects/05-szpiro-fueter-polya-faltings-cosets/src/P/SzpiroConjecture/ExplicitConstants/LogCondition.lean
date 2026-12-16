module
public import P.SzpiroConjecture.CanonicalHeightBounds.ComputableMaxFactorialCondition
public import P.SzpiroConjecture.CanonicalHeightBounds.XRepConditionCondition

@[expose] public section

namespace Corollaries

open Real

def LogCondition_34 (C : ℝ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖corollariesInProof_6 A B v‖ - 4 * Real.log ‖v‖| ≤ C * logCurveHeight A B

def LogDetCondition (C : ℝ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((matrixInProof_161 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(corollariesInProof_6 A B)^[m] (v b)‖ +
          3 * j * C * logCurveHeight A B)

def InjectiveXRepCondition (C : ℝ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → ShortWeierstrassPoint A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b ↦ (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
          ∀ b (i : ℕ), ¬ corollariesInProof_30 p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, filterLimUnder (P b) + C * 4 ^ j * j * logCurveHeight A B

def PrimeConditionLogCondition (C : ℝ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    logCurveHeight A B / 20 - C ≤ ∑ p ∈ natAbsPrimeFactors_3 A B, Real.log p

def PrimeConditionIsOfFinAddOrder_8 (c J₀ : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → J₀ ≤ logCurveHeight A B →
    ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → c * logCurveHeight A B ≤ filterLimUnder P

def corollariesInProof_136 (H : ℕ) : ℕ := (corollariesInProof_49 (1 + corollariesInProof_13 * H) + 1) ^ 2

def IsOfFinAddOrderCondition_2 (g : ℕ → ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ H : ℕ, logCurveHeight A B ≤ H →
    ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → 1 / (g H : ℝ) ≤ filterLimUnder P

def PrimeConditionIsOfFinAddOrder_12 (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    ∀ P : ShortWeierstrassPoint A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def WeierstrassCurveIsGloballyMinimal_32 (C : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ A B : ℤ, negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(negCubicDiscr A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ ShortWeierstrassPoint A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (shortWeierstrass A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def LogConditionCondition_6 : Prop := LogCondition_34 corollariesInProof_51

def LogConditionCondition_4 : Prop :=
  TendstoNaiveHeightCondition → XRepCondition → IsCoprimeGcdCondition → LogCondition_34 corollariesInProof_51 →
    NaiveHeightCondition corollariesInProof_13

def LogConditionCondition_7 : Prop :=
  LogCondition_34 corollariesInProof_51 → IsCoprimeGcdCondition → LogDetCondition corollariesInProof_51

def XRepConditionCorollariesCondition : Prop :=
  TendstoNaiveHeightCondition → XRepCondition → IsCoprimeGcdCondition → LogDetCondition corollariesInProof_51 →
    PrimeIsCoprimeCondition_4 → MatrixDetCondition_17 → PrimeMatrixCondition_9 → PrimeIsCoprimeCondition →
      InjectiveXRepCondition corollariesInProof_57

def CorollariesCondition_51 : Prop :=
  ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → PrimeConditionLogCondition (corollariesInProof_63 K)

def RangeFactorialCondition : Prop :=
  ∀ K : ℕ, CorollariesCondition_29 → InjectiveXRepCondition corollariesInProof_57 → PrimePadicValIntCondition → PrimeCondition_7 →
    PrimeConditionLogCondition (corollariesInProof_63 K) →
      PrimeConditionIsOfFinAddOrder_8 (1 / (rangeFactorial_9 : ℝ)) (corollariesInProof_61 K)

def NaiveHeightCardCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ H : ℕ, ∀ s : Finset (ShortWeierstrassPoint A B),
    (∀ P ∈ s, P.naiveHeight ≤ H) → s.card ≤ corollariesInProof_49 H

def CorollariesCondition_68 : Prop :=
  NaiveHeightCondition corollariesInProof_13 → CorollariesCondition_29 → NaiveHeightCardCondition →
    IsOfFinAddOrderCondition_2 corollariesInProof_136

def RangeFactorialCondition_2 : Prop :=
  ∀ K : ℕ, PrimeConditionIsOfFinAddOrder_8 (1 / (rangeFactorial_9 : ℝ)) (corollariesInProof_61 K) →
    IsOfFinAddOrderCondition_2 corollariesInProof_136 → PrimeConditionIsOfFinAddOrder_2 (jumpVojtaConst K)

def MaxFactorialCondition_3 : Prop :=
  ∀ K : ℕ, IsOfFinAddOrderCondition → NaiveHeightCondition corollariesInProof_13 → InjectiveXRepCondition corollariesInProof_57 →
    PrimeCondition_10 → PrimePadicValIntCondition → PrimeCondition_7 →
      PrimeConditionLogCondition (corollariesInProof_63 K) → NaiveHeightCardCondition →
        PrimeConditionIsOfFinAddOrder_12 (maxFactorial_3 K)

def CorollariesCondition_231 : Prop :=
  ∀ N : ℕ, CorollariesCondition_49 → PrimeConditionCondition_12 → PrimeConditionIsOfFinAddOrder_12 N →
    IsOfFinAddOrderAddOrderOfCondition N

def XRepConditionCondition_2 : Prop :=
  ∀ N : ℕ, XRepCondition → IsOfFinAddOrderAddOrderOfCondition N →
    IsOfFinAddOrderCardCondition (2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1)

def MaxCondition_32 : Prop :=
  ∀ c D τ : ℕ, MaxCondition_3 c → PrimeConditionIsOfFinAddOrder_2 (1 / (D : ℝ)) →
    NaiveHeightCondition corollariesInProof_13 → CorollariesCondition_25 → CorollariesCondition_29 →
      IsOfFinAddOrderCardCondition τ →
        PrimeConditionAddSubgroupCondition (max (4 * (c + corollariesInProof_13) * D + 1) (τ ^ 2))

def CorollariesCondition_234 : Prop :=
  ∀ c : ℝ, PrimeConditionIsOfFinAddOrder_2 c → PrimeConditionIsOfFinAddOrder_3 (c / 6)

def LogCondition_29 : Prop :=
  WeierstrassCurveIsGloballyMinimal_2 → WeierstrassCurveVariableChange_2 → WeierstrassCurveIsGloballyMinimal_32 (12 * Real.log 36)

def LogCondition_27 : Prop :=
  ∀ c : ℝ, PrimeConditionIsOfFinAddOrder_2 c → WeierstrassCurveIsGloballyMinimal_32 (12 * Real.log 36) → CorollariesCondition_24 →
    HeightLogHeightCondition → WeierstrassCurveIsGloballyMinimal_14 (c / 78)

end Corollaries
