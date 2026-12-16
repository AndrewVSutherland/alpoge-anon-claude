module
public import P.SzpiroConjecture.DiscriminantVolumes.Corollaries2
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace Corollaries.ConductorCount

open AbcStatement Corollaries.ConductorCountBounds WeierstrassCurve

def primeCondition_5 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) : Set (ℤ × ℤ) :=
  {q | PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧ (corollariesConductorCount_3 f q.1 q.2 : ℝ) ≤ X}

def PrimeConditionNcardCondition_4 (C : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X →
    (primeCondition_5 f X).Finite ∧
    |((primeCondition_5 f X).ncard : ℝ) - maxDescendedBlowupData f * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def MaxCondition_23 : Prop :=
  ∀ K C : ℕ → ℕ, NumberFieldFinrankCondition_22 K → CoprimeNaturalRadicalCondition C →
    PrimeConditionNcardCondition_4 (corollariesInProof_52 (maxInProof_21 K C) (allDegreesFormRange (maxInProof_21 K C)))

def MultipliablePrimesCondition : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f →
    Multipliable (fun p : Nat.Primes => towerConstantsMax f p) ∧ 0 < maxDescendedBlowupData f

def NcardCondition_6 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → (overField_2 X).Finite ∧
    |((overField_2 X).ncard : ℝ) - corollariesConductorCount_8 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def NcardCondition_7 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (overField_2 X).Finite ∧
    |((overField_2 X).ncard : ℝ) - corollariesConductorCount_8 * X ^ ((5 : ℝ) / 6)| ≤
      C * X ^ ((5 : ℝ) / 6 - 1 / 3240 + ε)

def AsymptoticsIsEquivalentCondition : Prop :=
  0 < corollariesConductorCount_8 ∧ (∀ X : ℝ, (overField_2 X).Finite) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun X : ℝ => ((overField_2 X).ncard : ℝ))
      fun X : ℝ => corollariesConductorCount_8 * X ^ ((5 : ℝ) / 6)

def NcardConditionMaxCondition : Prop :=
  ∀ K C : ℕ → ℕ, NumberFieldFinrankCondition_22 K → CoprimeNaturalRadicalCondition C →
    NcardCondition_6 (corollariesInProof_52 (maxInProof_21 K C) (allDegreesFormRange (maxInProof_21 K C)))

def QualitativeNaturalAbcNcardCondition : Prop := QualitativeNaturalAbc → MvPolynomialCardCondition_19 → NcardCondition_7

def QualitativeNaturalAbcCondition_13 : Prop := QualitativeNaturalAbc → MvPolynomialCardCondition_19 → AsymptoticsIsEquivalentCondition

def ComputableMaxCondition_3 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (corollariesInProof_52 (maxInProof_21 K C) (allDegreesFormRange (maxInProof_21 K C)))

def PrimeWeierstrassCurveCondition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E ∧ IsTateFormImpl W κ

def PrimeWeierstrassCurveCondition_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W W' : WeierstrassCurve ℤ_[p]) (κ κ' : KodairaSymbol), IsModelOf W E → IsModelOf W' E →
      IsTateFormImpl W κ → IsTateFormImpl W' κ' → κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation

def PrimeWeierstrassCurveCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E → IsTateFormImpl W κ →
      conductorExponent E + κ.componentCountImpl = W.Δ.valuation + 1

def PrimeConditionConductorCondition : Prop :=
  ∀ A B : ℤ, PrimeCondition A B → negCubicDiscr A B ≠ 0 →
    conductor (shortWeierstrass A B) = corollariesConductorCount_3 primeHaveI A B

end Corollaries.ConductorCount
