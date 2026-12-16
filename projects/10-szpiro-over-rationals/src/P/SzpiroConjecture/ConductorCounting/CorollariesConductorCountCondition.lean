module
public import P.SzpiroConjecture.ConductorCounting.PrimeConditionConductorCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds WeierstrassCurve

def VariableChangeCondition {p : ℕ} [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ r s t : ℤ_[p], W' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W

def PrimeCondition_26 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]), ¬ (p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b ^ 2 - 4 * a * c →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 2 * a * x + b ∧ (p : ℤ_[p]) ∣ a * x ^ 2 + b * x + c

def PrimeCondition_33 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]),
    (p : ℤ_[p]) ∣ a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 3 * x ^ 2 + 2 * a * x + b ∧
      (p : ℤ_[p]) ∣ x ^ 3 + a * x ^ 2 + b * x + c

def PrimeWeierstrassCurveCondition_40 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), (p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ →
    ∃ W' : WeierstrassCurve ℤ_[p], VariableChangeCondition W W' ∧ HasCuspAtOrigin W'

def PrimeWeierstrassCurveCondition_31 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCuspAtOrigin W →
    (p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
    ∃ W' : WeierstrassCurve ℤ_[p], VariableChangeCondition W W' ∧ HasCoefficientOrders W' 1 1 2 2 3

def PrimeWeierstrassCurveCondition_45 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (HasCoefficientOrders W 1 1 2 2 3 → (p : ℤ_[p]) ^ 7 ∣ cubicDisc W →
      ∃ W' : WeierstrassCurve ℤ_[p], VariableChangeCondition W W' ∧ HasCoefficientOrders W' 1 1 2 3 4) ∧
    (HasCoefficientOrders W 1 2 2 3 4 → (p : ℤ_[p]) ^ 5 ∣ W.b₆ →
      ∃ W' : WeierstrassCurve ℤ_[p], VariableChangeCondition W W' ∧ HasCoefficientOrders W' 1 2 3 3 5)

def PrimeConditionCondition_34 : Prop := PrimeCondition_26 → PrimeCondition_33 → PrimeWeierstrassCurveCondition_45

def PrimeWeierstrassCurveCondition_34 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    ¬ SatisfiesStarCondition W n →
    ∃ W' : WeierstrassCurve ℤ_[p], VariableChangeCondition W W' ∧ HasStarOrders W' (n + 1)

def PrimeConditionCondition_37 : Prop := PrimeCondition_26 → PrimeWeierstrassCurveCondition_34

def PrimeWeierstrassCurveCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ W.c₄ ∧ (p ≠ 2 → ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄)

def PrimeWeierstrassCurveCondition_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ_[p], VariableChangeCondition W W' ∧
      ((∃ κ, IsTateFormImpl W' κ) ∨ HasCoefficientOrders W' 1 2 3 4 6)

def CorollariesConductorCountCondition_6 : Prop := PrimeWeierstrassCurveCondition_40 → PrimeWeierstrassCurveCondition_31 → PrimeWeierstrassCurveCondition_45 → PrimeWeierstrassCurveCondition_34 → PrimeWeierstrassCurveCondition_4 → PrimeWeierstrassCurveCondition_8

def CorollariesConductorCountCondition_15 : Prop := PrimeWeierstrassCurveCondition_8 → PrimeWeierstrassCurveCondition_9

def PrimeWeierstrassCurveCondition_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), VariableChangeCondition W W' →
    HasCuspAtOrigin W → HasCuspAtOrigin W' →
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 2 ∣ W'.a₆) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W'.b₈) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
      (p : ℤ_[p]) ^ 3 ∣ W'.b₆)

def PrimeWeierstrassCurveCondition_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), VariableChangeCondition W W' →
    (HasCoefficientOrders W 1 1 2 2 3 → HasCoefficientOrders W' 1 1 2 2 3 →
      (p : ℤ_[p]) ^ 7 ∣ cubicDisc W → (p : ℤ_[p]) ^ 7 ∣ cubicDisc W') ∧
    (HasCoefficientOrders W 1 1 2 3 4 → HasCoefficientOrders W' 1 1 2 3 4 →
      (p : ℤ_[p]) ^ 2 ∣ W.a₂ → (p : ℤ_[p]) ^ 2 ∣ W'.a₂)

def PrimeWeierstrassCurveCondition_21 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), VariableChangeCondition W W' →
    (HasCoefficientOrders W 1 2 2 3 4 → HasCoefficientOrders W' 1 2 2 3 4 →
      (p : ℤ_[p]) ^ 5 ∣ W.b₆ → (p : ℤ_[p]) ^ 5 ∣ W'.b₆) ∧
    (HasCoefficientOrders W 1 2 3 3 5 → HasCoefficientOrders W' 1 2 3 3 5 →
      (p : ℤ_[p]) ^ 4 ∣ W.a₄ → (p : ℤ_[p]) ^ 4 ∣ W'.a₄) ∧
    (HasCoefficientOrders W 1 2 3 4 5 → HasCoefficientOrders W' 1 2 3 4 5 →
      (p : ℤ_[p]) ^ 6 ∣ W.a₆ → (p : ℤ_[p]) ^ 6 ∣ W'.a₆)

def PrimeWeierstrassCurveCondition_24 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (n : ℕ), VariableChangeCondition W W' → 1 ≤ n →
    HasStarOrders W n → HasStarOrders W' n → SatisfiesStarCondition W n → SatisfiesStarCondition W' n

def PrimeWeierstrassCurveCondition_13 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol),
    VariableChangeCondition W W' → IsTateFormImpl W κ →
    (∀ κ' : KodairaSymbol, IsTateFormImpl W' κ' → κ = κ') ∧ ¬ HasCoefficientOrders W' 1 2 3 4 6

def CorollariesConductorCountCondition_16 : Prop :=
  PrimeWeierstrassCurveCondition_10 → PrimeWeierstrassCurveCondition_11 → PrimeWeierstrassCurveCondition_21 → PrimeWeierstrassCurveCondition_24 → PrimeWeierstrassCurveCondition_13

def CorollariesConductorCountCondition_5 : Prop := PrimeWeierstrassCurveCondition_13 → PrimeWeierstrassCurveCondition_22

def PrimeWeierstrassCurveCondition_48 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), W.Δ ≠ 0 →
    IsTateFormImpl W κ → κ.componentCountImpl ≤ W.Δ.valuation + 1

def CorollariesConductorCountCondition_19 : Prop := PrimeWeierstrassCurveCondition_4 → PrimeWeierstrassCurveCondition_48

def CorollariesConductorCountCondition_9 : Prop := PrimeWeierstrassCurveCondition_22 → PrimeWeierstrassCurveCondition_48 → PrimeWeierstrassCurveCondition_2

def PrimeWeierstrassCurveCondition_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol) (T : ℕ), 7 ≤ T →
    (∀ n, κ = .typeIStar n → n + 5 ≤ T) → W'.a₁ = W.a₁ → W'.a₂ = W.a₂ → W'.a₃ = W.a₃ →
    (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ → (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ → W'.Δ ≠ 0 →
    W'.Δ.valuation = W.Δ.valuation → W.Δ ≠ 0 → IsTateFormImpl W κ → IsTateFormImpl W' κ

def PrimeWeierstrassCurveCondition_20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℤ) (W : WeierstrassCurve ℤ_[p]), negCubicDiscr A B ≠ 0 →
    IsModelOf W ((shortWeierstrass A B).baseChange ℚ_[p]) →
    W.Δ ≠ 0 ∧
    (padicValInt p (16 * negCubicDiscr A B) < W.Δ.valuation → 48 * (p : ℤ_[p]) ^ 4 ∣ W.c₄) ∧
    ∀ (A' B' : ℤ) (M T : ℕ), A ≡ A' [ZMOD (p : ℤ) ^ M] → B ≡ B' [ZMOD (p : ℤ) ^ M] →
      2 * T + padicValInt p (16 * negCubicDiscr A B) ≤ 2 * M + W.Δ.valuation →
      3 * T + 6 + padicValInt p (16 * negCubicDiscr A B) ≤ 3 * M + W.Δ.valuation →
      ∃ W' : WeierstrassCurve ℤ_[p], IsModelOf W' ((shortWeierstrass A' B').baseChange ℚ_[p]) ∧
        W'.a₁ = W.a₁ ∧ W'.a₂ = W.a₂ ∧ W'.a₃ = W.a₃ ∧ (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ ∧
        (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ ∧
        W'.Δ * (negCubicDiscr A B : ℤ_[p]) = W.Δ * (negCubicDiscr A' B' : ℤ_[p])

def ZMODConditionCondition_2 : Prop :=
  PrimeWeierstrassCurveCondition_20 → PrimeWeierstrassCurveCondition_18 → PrimeWeierstrassCurveCondition_4 → ZMODCondition_2 primeHaveI

def PrimeWeierstrassCurveCondition_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol),
    W.Δ ≠ 0 → IsTateFormImpl W κ → ¬ ((p : ℤ_[p]) ^ 4 ∣ W.c₄ ∧ (p : ℤ_[p]) ^ 12 ∣ W.Δ) ∧
    (¬ (p : ℤ_[p]) ∣ W.Δ → κ.componentCountImpl = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → ¬ (p : ℤ_[p]) ∣ W.c₄ → 1 + κ.componentCountImpl = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ → 2 + κ.componentCountImpl = W.Δ.valuation + 1)

def PrimeWeierstrassCurveCondition_29 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol),
    (∀ n, κ ≠ .typeI n) → (∀ n, κ ≠ .typeIStar (n + 1)) → W.Δ ≠ 0 → IsTateFormImpl W κ →
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = κ.componentCountImpl + 1

def PrimeWeierstrassCurveCondition_43 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → W.Δ ≠ 0 →
    HasStarOrders W n → SatisfiesStarCondition W n → (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = n + 6

def CorollariesConductorCountCondition_7 : Prop := PrimeWeierstrassCurveCondition_29 → PrimeWeierstrassCurveCondition_43 → PrimeWeierstrassCurveCondition_4 → PrimeWeierstrassCurveCondition_16

def PrimeCondition_34 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ, CorollariesConductorCountCondition p A B → negCubicDiscr A B ≠ 0 →
    primeHaveI p A B = corollariesInProof_14 p A B

def PrimeConditionCondition_29 : Prop := PrimeWeierstrassCurveCondition_9 → PrimeWeierstrassCurveCondition_16 → PrimeCondition_34

def PrimeConditionCondition_41 : Prop := PrimeCondition_34 → PrimeConditionConductorCondition

def VariableChangeWeierstrassCurve : Prop :=
  ∀ (C : VariableChange ℚ) (E : WeierstrassCurve ℚ), conductor (C • E) = conductor E

def WeierstrassCurvePrimeCondition_12 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ A B : ℤ, PrimeCondition A B ∧ negCubicDiscr A B ≠ 0 ∧
    overField (shortWeierstrass A B) = overField E

def PrimeConditionWeierstrassCurve : Prop :=
  ∀ A B A' B' : ℤ, PrimeCondition A B → PrimeCondition A' B' →
    overField (shortWeierstrass A B) = overField (shortWeierstrass A' B') → A = A' ∧ B = B'

def BijOnWeierstrassCurveCondition : Prop :=
  ∀ X : ℝ, Set.BijOn (fun q : ℤ × ℤ => overField (shortWeierstrass q.1 q.2))
    (primeCondition_5 primeHaveI X) (overField_2 X)

def CorollariesConductorCountCondition_14 : Prop :=
  WeierstrassCurvePrimeCondition_12 → PrimeConditionWeierstrassCurve → VariableChangeWeierstrassCurve → PrimeConditionConductorCondition →
    BijOnWeierstrassCurveCondition

end Corollaries.ConductorCount
