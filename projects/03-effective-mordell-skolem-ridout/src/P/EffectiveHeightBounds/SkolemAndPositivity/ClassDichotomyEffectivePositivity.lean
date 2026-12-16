import P.EffectiveHeightBounds.LinearRecurrences.IsClassForm

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

def InjectiveExpPolySumCondition : Prop :=
  ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Function.Injective β → (∀ i, β i ≠ 0) →
    (∀ m, expPolySum β Q m = 0) → ∀ i, Q i = 0

def IsRecurrenceSkolemPeriodCondition_2 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ ArithmeticRothCondition β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def IsRecurrenceNumberFieldCondition (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      ∀ r < skolemPeriod k, ∃ (s : ℕ) (β : Fin s → K) (Q : Fin s → K[X]) (D : K), D ≠ 0 ∧
        IsIntegralCondition (B k H) D ∧ (∀ i, IsIntegralCondition (B k H) (β i)) ∧
        (∀ i j, IsIntegralCondition (B k H) ((Q i).coeff j)) ∧
        IsClassForm u (skolemPeriod k) r (fun i => σ (β i))
          (fun i => C (σ D)⁻¹ * (Q i).map σ)

def ComputableCondition_46 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ IsRecurrenceNumberFieldCondition B

def IsRecurrenceSkolemPeriodCondition : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ ArithmeticRothCondition β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def ArithmeticRothCondition_37 : Prop :=
  InjectiveExpPolySumCondition → IsRecurrenceSkolemPeriodCondition_2 → IsRecurrenceSkolemPeriodCondition

def IsRecurrenceSkolemPeriodCondition_7 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → ¬IsOscillatingClass β Q →
        ∃ i, β i = (dominantModulus β : ℂ) ∧ (Q i).natDegree = dominantDegree β Q

def IsRecurrenceSkolemPeriodCondition_3 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → ¬IsStableClass β Q → ¬IsOscillatingClass β Q →
        1 ≤ dominantDegree β Q ∧ ∃ j ∈ dominantIndices β,
          β j ≠ (dominantModulus β : ℂ) ∧ (Q j).natDegree = dominantDegree β Q

def ArithmeticRothCondition_36 : Prop :=
  IsRecurrenceSkolemPeriodCondition → IsRecurrenceSkolemPeriodCondition_7 → IsRecurrenceSkolemPeriodCondition_3 → IsRecurrenceSkolemPeriodCondition_5

def ComputableCondition_30 : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ IsRecurrenceSkolemPeriodCondition_4 N

def ComputableCondition_17 : Prop :=
  ∃ N W : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ W ∧ IsRecurrenceSkolemPeriodCondition_6 N W

def IsRecurrenceSkolemPeriodCondition_10 (N' : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      dominantCount β Q = 6 → ¬IsCriticalClass 7 β Q → ¬IsStableClass β Q →
        ∃ m, N ≤ m ∧ m ≤ N' N k H ∧ u (skolemPeriod k * m + r) < 0

def ComputableCondition_43 : Prop :=
  ∃ N' : ℕ × ℕ × ℕ → ℕ, Computable N' ∧ IsRecurrenceSkolemPeriodCondition_10 fun N k H => N' (N, k, H)

def ComputableConditionClassDichotomy : Prop :=
  IsRecurrenceSkolemPeriodCondition_5 → ComputableCondition_30 → ComputableCondition_17 → ComputableCondition_43 →
    ClassDichotomyEffective fun _ β Q => IsTameClass β Q

def InitIsRecListCondition : Prop :=
  ∀ a init : List ℤ, IsRecList a init →
    IsRecurrence a.length (initNatAbs a init) (fun i => a.get i) (listRecurrence a init)

def ClassDichotomyEffectivePositivity : Prop :=
  ∀ P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop, ClassDichotomyEffective P →
    PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P

end Arithmetic.Roth.Positivity
