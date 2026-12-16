module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities3
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocConditionCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCondition2

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Polynomial Arithmetic.IntegerAbcCorollaries

def CastRingHomSeparableCondition_30 (R : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (R f.natDegree H j : ℝ) * (naturalRadical (f.eval m).natAbs : ℝ)

def ArithmeticConditionCondition_36 : Prop := ∀ T : ℕ → ℕ → ℕ, ArithmeticCondition_44 T → CastRingHomSeparableCondition_30 (arithmeticExplicitInequalities_4 T)

def RangeCoeffCondition : Prop :=
  ∀ (k i : ℕ), |(∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i| ≤
    ((Nat.factorial (k + 1) : ℕ) : ℤ)

def FactorialCondition_13 : Prop :=
  RangeCoeffCondition → ∀ R : ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_30 R →
    NaturalRadicalIocCondition (fun k j => R k (Nat.factorial (k + 1)) j + 1)

def IocCondition (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (primeFactorsFactorization_2 m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def IocConditionCondition_2 : Prop :=
  NaturalRadicalCondition_5 → NaturalRadicalCondition_4 → ∀ c : ℕ → ℕ → ℕ, NaturalRadicalIocCondition c →
    IocCondition (arithmeticExplicitInequalities_30 c)

def CoeffEvalCondition_3 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ m : ℤ, m ≠ 0 →
    |((f.eval m : ℤ) : ℝ)| ≤ ((f.natDegree + 1) * H : ℕ) * |(m : ℝ)| ^ f.natDegree

def CastRingHomSeparableCondition_15 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (idealInProof_18 S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def ArithmeticExplicitInequalities_4 : Prop :=
  NaturalRadicalIdealCondition → CoeffEvalCondition_3 → ∀ R : ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_30 R →
    CastRingHomSeparableCondition_15 (arithmeticExplicitInequalities_31 R)

def ComputableCondition_106 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T →
    Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_4 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (factorialInProof_60 T) ∧ Computable₂ (factorialInProof_71 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_13 T x.1 x.2.1 x.2.2)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
