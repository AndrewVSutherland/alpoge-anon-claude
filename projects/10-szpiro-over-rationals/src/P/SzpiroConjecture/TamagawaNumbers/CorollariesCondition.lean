module
public import P.SzpiroConjecture.TamagawaNumbers.NonsingularPoints

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

section existsSmall_3

variable {p : ℕ} [Fact p.Prime]

def CorollariesCondition_33 (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧ ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1

theorem affineIff (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ nonsingularPoints W ↔ ¬ CorollariesCondition_33 W x y := by
  refine ⟨fun hP => hP x y h rfl, fun hP x' y' h' hEqImpl => ?_⟩
  obtain ⟨rfl, rfl⟩ := Affine.Point.some.inj hEqImpl
  exact hP

theorem zeroMemNonsingularPoints (W : WeierstrassCurve ℤ_[p]) : 0 ∈ nonsingularPoints W :=
  fun _ _ _ h => nomatch h

def ToAffineEquationCondition (W : WeierstrassCurve ℤ_[p]) (x y : ℤ_[p]) : Prop :=
  W.toAffine.Equation x y ∧ (p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y

theorem weierstrassCurve_20 : ToAffineEquationCondition (⟨0, 0, 0, p, 0⟩ : WeierstrassCurve ℤ_[p]) 0 0 :=
  ⟨by simp [Affine.equation_iff], dvd_zero _, dvd_zero _⟩

def CorollariesCondition_62 (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℤ_[p], ToAffineEquationCondition W x₁ y₁ → ToAffineEquationCondition W x₂ y₂ → x₁ ∈ A → x₂ ∈ A →
    ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ y₁ + y₂ + W.a₁ * x₁ + W.a₃ ∧
      ¬ (p : ℤ_[p]) ^ (k + 1) ∣
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂

def CorollariesCondition_165 (W : WeierstrassCurve ℤ_[p]) (B : Set ℤ_[p]) : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ_[p], ToAffineEquationCondition W x y → x ∈ B →
    (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ 2 * y + W.a₁ * x + W.a₃

def CorollariesCondition_430 (W : WeierstrassCurve ℤ_[p]) (m : ℕ) : Prop :=
  ∃ S T : List (Set ℤ_[p]), (∀ A ∈ S, CorollariesCondition_62 W A) ∧ (∀ B ∈ T, CorollariesCondition_165 W B) ∧
    (∀ x y : ℤ_[p], ToAffineEquationCondition W x y → (∃ A ∈ S, x ∈ A) ∨ ∃ B ∈ T, x ∈ B) ∧
    S.length + 2 * T.length ≤ m

def IsUnitCondition_2 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  IsUnit W.b₂ ∧ W.b₈ ∣ W.b₄ ∧ W.b₈ ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ ∧ W.b₈ ≠ 0

theorem weierstrassCurve_29 : IsUnitCondition_2 (⟨1, 0, 0, 0, p⟩ : WeierstrassCurve ℤ_[p]) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [IsUnitCondition_2, b₂, b₄, b₆, b₈, hp]

end existsSmall_3

def AddSubgroupIndexCondition : Prop :=
  ∀ (G : Type) [AddCommGroup G] (H : AddSubgroup G) (S T : List (Set G)),
    (∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, x - y ∈ H) → (∀ B ∈ T, ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H ∨ x + y ∈ H) →
    (∀ g : G, g ∈ H ∨ (∃ A ∈ S, g ∈ A) ∨ ∃ B ∈ T, g ∈ B) →
    1 ≤ H.index ∧ H.index ≤ 1 + S.length + 2 * T.length

def PrimeCondition_13 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (y c : ℤ_[p]) (k : ℕ), (p : ℤ_[p]) ^ (k + 1) ∣ c →
    (p : ℤ_[p]) ^ (2 * k + 1) ∣ y * (y + c) → (p : ℤ_[p]) ^ (k + 1) ∣ y

def PrimeWeierstrassCurveCondition_23 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₀ y₀ x y : ℚ_[p]),
    (W.baseChange ℚ_[p]).toAffine.Equation x₀ y₀ → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    CorollariesCondition_33 W x₀ y₀ → ‖x - x₀‖ < 1 → CorollariesCondition_33 W x y

open Classical in
def PrimeWeierstrassCurveCondition_47 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point),
    P ∉ nonsingularPoints W → Q ∈ nonsingularPoints W → P + Q ∉ nonsingularPoints W

def CorollariesCondition_401 : Prop := PrimeWeierstrassCurveCondition_23 → PrimeWeierstrassCurveCondition_47

def CorollariesCondition_368 : Prop := PrimeWeierstrassCurveCondition_47 → PrimeWeierstrassCurveCondition_6

def PrimeWeierstrassCurveCondition_19 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (x y X Y : ℚ_[p]), X = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * x + C.r →
    Y = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 3 * y + ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * C.s * x + C.t →
    (((C • W).baseChange ℚ_[p]).toAffine.Equation x y ↔
      (W.baseChange ℚ_[p]).toAffine.Equation X Y) ∧
    (CorollariesCondition_33 (C • W) x y ↔ CorollariesCondition_33 W X Y)

def CorollariesCondition_384 : Prop :=
  WeierstrassCurveVariableChange → PrimeWeierstrassCurveCondition_23 → PrimeWeierstrassCurveCondition_19 → PrimeWeierstrassCurveCondition_5

def PrimeWeierstrassCurveCondition_28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), ¬ (p : ℤ_[p]) ∣ W.Δ → localIndex W = 1

def PrimeWeierstrassCurveCondition_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsTateFormImpl W κ →
    (∀ n, κ ≠ .typeI n) → ∃ C : VariableChange ℤ_[p],
      HasCoefficientOrders (C • W) 1 1 1 1 1 ∧ IsTateFormImpl (C • W) κ

def PrimeWeierstrassCurveCondition_36 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]),
    HasCoefficientOrders W 1 1 1 1 1 → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    CorollariesCondition_33 W x y → ‖x‖ < 1 ∧ ‖y‖ < 1

def CorollariesCondition_468 : Prop := PrimeWeierstrassCurveCondition_36 → PrimeWeierstrassCurveCondition_7

def PrimeWeierstrassCurveCondition_33 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (m : ℕ),
    HasCoefficientOrders W 1 1 1 1 1 → CorollariesCondition_430 W m →
    1 ≤ localIndex W ∧ localIndex W ≤ m + 1

def CorollariesCondition_449 : Prop := AddSubgroupIndexCondition → PrimeWeierstrassCurveCondition_36 → PrimeWeierstrassCurveCondition_7 → PrimeWeierstrassCurveCondition_33

def PrimeWeierstrassCurveCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCoefficientOrders W 1 1 1 1 1 →
    (IsTateFormImpl W .typeII → CorollariesCondition_430 W 0) ∧ (IsTateFormImpl W .typeIII → CorollariesCondition_430 W 1) ∧
      (IsTateFormImpl W .typeIV → CorollariesCondition_430 W 2)

def PrimeWeierstrassCurveCondition_32 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (IsTateFormImpl W .typeIVStar → CorollariesCondition_430 W 2) ∧
      (IsTateFormImpl W .typeIIIStar → CorollariesCondition_430 W 1) ∧
      (IsTateFormImpl W .typeIIStar → CorollariesCondition_430 W 0)

def PrimeConditionCondition_40 : Prop := PrimeCondition_13 → PrimeWeierstrassCurveCondition_32

def PrimeWeierstrassCurveCondition_41 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    IsTateFormImpl W (.typeIStar 0) → CorollariesCondition_430 W 3

def PrimeConditionCondition_25 : Prop := PrimeCondition_13 → PrimeWeierstrassCurveCondition_41

def PrimeWeierstrassCurveCondition_38 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    ∀ x y : ℤ_[p], ToAffineEquationCondition W x y → (p : ℤ_[p]) ^ 2 ∣ y ∧
      ((p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ ((n + 3) / 2) ∣ x)

def PrimeConditionCondition_31 : Prop := PrimeCondition_13 → PrimeWeierstrassCurveCondition_38

def PrimeWeierstrassCurveCondition_44 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    CorollariesCondition_62 W {x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}

def CorollariesCondition_275 : Prop := PrimeWeierstrassCurveCondition_38 → PrimeWeierstrassCurveCondition_44

def PrimeWeierstrassCurveCondition_30 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Odd n →
    IsTateFormImpl W (.typeIStar n) → CorollariesCondition_430 W 3

def CorollariesCondition_433 : Prop := PrimeWeierstrassCurveCondition_38 → PrimeWeierstrassCurveCondition_44 → PrimeWeierstrassCurveCondition_30

def PrimeWeierstrassCurveCondition_37 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Even n → 1 ≤ n →
    IsTateFormImpl W (.typeIStar n) → CorollariesCondition_430 W 3

def PrimeConditionCondition_35 : Prop := PrimeCondition_13 → PrimeWeierstrassCurveCondition_38 → PrimeWeierstrassCurveCondition_44 → PrimeWeierstrassCurveCondition_37

def PrimeWeierstrassCurveCondition_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 → (p : ℤ_[p]) ∣ W.Δ →
    ¬ (p : ℤ_[p]) ∣ W.c₄ → ∃ C : VariableChange ℤ_[p],
      IsUnitCondition_2 (C • W) ∧ Associated (C • W).b₈ W.Δ

def PrimeWeierstrassCurveCondition_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), IsUnitCondition_2 W →
    (W.baseChange ℚ_[p]).toAffine.Equation x y → CorollariesCondition_33 W x y → ‖x‖ < 1

def PrimeWeierstrassCurveCondition_46 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), IsUnitCondition_2 W →
    Odd W.b₈.valuation → (W.baseChange ℚ_[p]).toAffine.Equation x y → ‖W.b₈‖ < ‖x‖ ^ 2

def PrimeConditionCondition_24 : Prop := PrimeCondition_13 → PrimeWeierstrassCurveCondition_46

open Classical in
def PrimeWeierstrassCurveCondition_49 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point), IsUnitCondition_2 W →
    (‖P.xRep 0‖ = ‖Q.xRep 0‖ → P - Q ∈ nonsingularPoints W ∨ P + Q ∈ nonsingularPoints W) ∧
      (‖P.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → ‖Q.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → P - Q ∈ nonsingularPoints W)

def CorollariesCondition_373 : Prop := AbsoluteValueWeierstrassCurve → PrimeWeierstrassCurveCondition_15 → PrimeWeierstrassCurveCondition_49

def PrimeWeierstrassCurveCondition_39 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), IsUnitCondition_2 W →
    1 ≤ localIndex W ∧ localIndex W ≤ W.b₈.valuation

def CorollariesCondition_480 : Prop := AddSubgroupIndexCondition → PrimeWeierstrassCurveCondition_15 → PrimeWeierstrassCurveCondition_46 → PrimeWeierstrassCurveCondition_49 → PrimeWeierstrassCurveCondition_39

def TamagawaProductWeierstrassCurve : Prop := tamagawaProduct (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

def CorollariesCondition_441 : Prop := PrimeWeierstrassCurveCondition_6 → PrimeWeierstrassCurveCondition → TamagawaProductWeierstrassCurve

end Corollaries
