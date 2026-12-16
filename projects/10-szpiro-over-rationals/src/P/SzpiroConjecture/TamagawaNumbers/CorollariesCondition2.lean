module
public import P.SzpiroConjecture.TamagawaNumbers.NonsingularPoints
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

def CorollariesCondition_412 : Prop := VariableChangeWeierstrassCurve → WeierstrassCurveVariableChange_4

def CorollariesCondition_417 : Prop := PrimeWeierstrassCurveCondition_8 → WeierstrassCurvePrimeCondition_8

def PrimeWeierstrassCurveCondition_35 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsTateFormImpl W κ →
    (∀ n, κ ≠ .typeI n) → (p : ℤ_[p]) ∣ W.c₄ ∧ (p : ℤ_[p]) ^ (κ.componentCountImpl + 1) ∣ W.Δ

def CorollariesCondition_361 : Prop := PrimeWeierstrassCurveCondition_4 → PrimeWeierstrassCurveCondition_35

def WeierstrassCurveIsTateFormCondition (p : ℕ) [Fact p.Prime] (κ : KodairaSymbol) (e : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ_[p], IsTateFormImpl W κ → ¬ (p : ℤ_[p]) ^ e ∣ W.Δ

def PrimeWeierstrassCurveCondition_42 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    SatisfiesStarCondition W n → (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.b₈

def TypeIITypeIIICondition : Prop :=
  WeierstrassCurveIsTateFormCondition 3 .typeII 6 ∧ WeierstrassCurveIsTateFormCondition 3 .typeIII 7 ∧ WeierstrassCurveIsTateFormCondition 3 .typeIV 8

def TypeIVStarTypeIIIStarCondition : Prop :=
  WeierstrassCurveIsTateFormCondition 3 .typeIVStar 12 ∧ WeierstrassCurveIsTateFormCondition 3 .typeIIIStar 13 ∧
    WeierstrassCurveIsTateFormCondition 3 .typeIIStar 14

def TypeIStarCondition : Prop := ∀ n : ℕ, WeierstrassCurveIsTateFormCondition 3 (.typeIStar n) (n + 10)

def CorollariesCondition_289 : Prop := PrimeWeierstrassCurveCondition_42 → TypeIStarCondition

def TypeIITypeIVCondition : Prop :=
  WeierstrassCurveIsTateFormCondition 2 .typeII 9 ∧ WeierstrassCurveIsTateFormCondition 2 .typeIV 11 ∧ WeierstrassCurveIsTateFormCondition 2 .typeIVStar 15

def TypeIIITypeIIIStarCondition : Prop := WeierstrassCurveIsTateFormCondition 2 .typeIII 10 ∧ WeierstrassCurveIsTateFormCondition 2 .typeIIIStar 16

def TypeIStarTypeIIStarCondition : Prop := WeierstrassCurveIsTateFormCondition 2 (.typeIStar 0) 13 ∧ WeierstrassCurveIsTateFormCondition 2 .typeIIStar 17

def OddTypeIStarCondition : Prop := ∀ n : ℕ, Odd n → WeierstrassCurveIsTateFormCondition 2 (.typeIStar n) (n + 13)

def CorollariesCondition_381 : Prop := PrimeWeierstrassCurveCondition_42 → OddTypeIStarCondition

def EvenTypeIStarCondition : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → WeierstrassCurveIsTateFormCondition 2 (.typeIStar n) (n + 13)

def CorollariesCondition_346 : Prop := PrimeWeierstrassCurveCondition_42 → EvenTypeIStarCondition

def WeierstrassCurvePrimeCondition_10 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ f : ℕ, f = conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) →
      (¬ (p : ℤ) ∣ W.Δ → f = 0) ∧ ((p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → f = 1) ∧
        ((p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f ∧ f ≤ 2 + padicValNat p 1728)

def CorollariesCondition_419 : Prop :=
  PrimeWeierstrassCurveCondition_2 → WeierstrassCurvePrimeCondition_8 → PrimeWeierstrassCurveCondition_3 → WeierstrassCurvePrimeCondition_10

def CorollariesCondition_330 : Prop := WeierstrassCurvePrimeCondition_10 → WeierstrassCurveIsGloballyMinimal_10 ∧ WeierstrassCurveIsGloballyMinimal_12

def ConductorWeierstrassCurveCondition_2 : Prop := ConductorCount.conductor (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11

def CorollariesCondition_337 : Prop := PrimeWeierstrassCurveCondition_2 → ConductorWeierstrassCurveCondition_2

end Corollaries
