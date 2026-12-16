module
public import P.SzpiroConjecture.DiscriminantVolumes.KodairaSymbol
public import P.SzpiroConjecture.LSeriesBounds.SizeRoot

@[expose] public section

namespace Corollaries

open AbcStatement Corollaries.ConductorCount Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def WeierstrassCurveVariableChange_4 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
    W.baseChange ℚ = C • E ∧ IsGloballyMinimal W ∧ ConductorCount.conductor (W.baseChange ℚ) = ConductorCount.conductor E

def WeierstrassCurveIsGloballyMinimal_10 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    1 ≤ ConductorCount.conductor (W.baseChange ℚ) ∧ corollariesInProof_3 W ∣ ConductorCount.conductor (W.baseChange ℚ)

def WeierstrassCurveIsGloballyMinimal_12 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ConductorCount.conductor (W.baseChange ℚ) ∣ 1728 * corollariesInProof_3 W

def nonsingularPoints {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

noncomputable def localIndex {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (nonsingularPoints W)).index

noncomputable def tamagawaProduct (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    localIndex (W.baseChange ℤ_[p])

def WeierstrassCurveIsGloballyMinimal_15 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    (∀ (p : ℕ) [Fact p.Prime], 1 ≤ localIndex (W.baseChange ℤ_[p]) ∧
      localIndex (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ)) ∧
    tamagawaProduct W ≤ W.Δ.natAbs.divisors.card

def NaturalInequalityAtWeierstrass_5 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    IsGloballyMinimal W → ∀ N : ℕ, N = ConductorCount.conductor (W.baseChange ℚ) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ sizeRoot ε K N ^ 12 ∧
      faltingsHeightInt W ≤ log (sizeRoot ε K N) ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * sizeRoot ε K N ^ (12 / k : ℝ)

def NaturalInequalityAtWeierstrass_4 : Prop :=
  WeierstrassCurveCuspFormCondition_5 → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∀ N : ℕ, N = ConductorCount.conductor (W.baseChange ℚ) →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), IsGloballyMinimalCastRingHom W L f ∧
        M ∣ 1728 * N ∧ N ∣ 1728 * M ∧ 1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * sizeRoot ε K N ^ 2

def WeierstrassCurvePrimeCondition_8 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ (C : VariableChange ℤ_[p]) (κ : KodairaSymbol), C.u = 1 ∧ IsTateFormImpl (C • W.baseChange ℤ_[p]) κ

def PrimeWeierstrassCurveCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), W.Δ ≠ 0 → IsTateFormImpl W κ →
    (∀ n, κ ≠ .typeI n) → (p : ℤ_[p]) ∣ W.c₄ ∧ κ.componentCountImpl + 1 ≤ W.Δ.valuation ∧
      W.Δ.valuation ≤ κ.componentCountImpl + 1 + padicValNat p 1728

def PrimeWeierstrassCurveCondition_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    (AddSubgroup.closure (nonsingularPoints W) : Set _) = nonsingularPoints W

def PrimeWeierstrassCurveCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]),
    localIndex (C • W) = localIndex W

def PrimeWeierstrassCurveCondition_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₁ y₁ x₂ y₂ : ℚ_[p]) (h₁ h₂) (r : ℝ),
    HasCoefficientOrders W 1 1 1 1 1 → ‖x₁‖ < 1 → ‖x₂‖ < 1 → 0 < r →
    (‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) →
      (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.baseChange ℚ_[p]).toAffine.Point) ∈ nonsingularPoints W

def PrimeWeierstrassCurveCondition_26 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), W.Δ ≠ 0 → IsTateFormImpl W κ →
    (∀ n, κ ≠ .typeI n) → 1 ≤ localIndex W ∧ localIndex W ≤ min 4 κ.componentCountImpl

def CorollariesCondition_171 : Prop := PrimeWeierstrassCurveCondition_5 → PrimeWeierstrassCurveCondition_7 → PrimeWeierstrassCurveCondition_26

def PrimeWeierstrassCurveCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), IsTateFormImpl W (.typeI n) →
    1 ≤ localIndex W ∧ localIndex W ≤ max n 1

def CorollariesCondition_255 : Prop := PrimeWeierstrassCurveCondition_5 → AbsoluteValueWeierstrassCurve → PrimeWeierstrassCurveCondition

def CorollariesCondition_478 : Prop :=
  WeierstrassCurvePrimeCondition_8 → PrimeWeierstrassCurveCondition_3 → PrimeWeierstrassCurveCondition_5 → PrimeWeierstrassCurveCondition_26 → PrimeWeierstrassCurveCondition →
    WeierstrassCurveIsGloballyMinimal_15

def ConductorWeierstrassCurveCondition : Prop :=
  ConductorCount.conductor (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11 ∧
    tamagawaProduct (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

end Corollaries
