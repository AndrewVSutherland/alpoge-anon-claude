module
public import P.BombieriLangHeights.GeneralTypeModels.BigDivisorial

@[expose] public section

noncomputable section
namespace Arithmetic.V.SchemeSetting
open MvPolynomial

def CharZeroMvPolynomialCondition_55 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (ξ : ℕ → K) (W : MvPolynomial ℕ ℤ),
  W ∈ supported ℤ (Set.Iio (a + n + 1)) → aeval ξ W = 0 →
    (∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ξ f = 0 → W ∣ f) →
    (∀ κ : K, ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio (a + n)) ∧ p ∈ supported ℤ (Set.Iio (a + n + 1)) ∧
      aeval ξ D ≠ 0 ∧ aeval ξ D * κ = aeval ξ p) →
    ∀ (J : ℕ) (A : Fin J → EtaleChart (fun i : Fin a => ξ i) n), ValuationSubringGenCondition A →
      ∃ P : SearchProcedureCarrier_2, P.1.val X = W ∧ P.check a (a + n) = true

def ArithmeticSchemeSettingCondition_27 : Prop := SearchProcedureMvPolynomialCondition → CharZeroMvPolynomialCondition_55

def ArithmeticSchemeSettingCondition_28 : Prop := CharZeroMvPolynomialCondition_55 → LiftDualConditionCondition_9

end Arithmetic.V.SchemeSetting
