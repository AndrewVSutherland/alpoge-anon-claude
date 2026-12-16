module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.SupportLeCard

@[expose] public section

open Polynomial

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl

def NumberFieldMvPolynomialCondition_21 : Prop :=
  ∀ f g k : ℤ[X], f = g * k → f ≠ 0 → supportSup_8 g ≤ factorialInProof_17 f.natDegree (supportSup_8 f)

def CastRingHomMahlerMeasureCondition : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → 1 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure

def NatDegreeSupportSupCondition : Prop :=
  ∀ (f g : ℤ[X]) (m n h : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → supportSup_8 f ≤ h → supportSup_8 g ≤ h →
    (f.resultant g m n).natAbs ≤ factorialInProof_113 m n h

def MvPolynomialDegreeOfCondition_6 : Prop :=
  ∀ (n D : ℕ) (f : MvPolynomial (Fin n) ℤ), (∀ i, f.degreeOf i ≤ D) →
    supportSup_8 (supportLeCard n D f) = supportSup_6 f ∧ (supportLeCard n D f).natDegree ≤ (D + 1) ^ n ∧ (supportLeCard n D f = 0 → f = 0)

def MvPolynomialDegreeOfCondition_4 : Prop :=
  ∀ (n D : ℕ) (f g k : MvPolynomial (Fin n) ℤ), f = g * k → f ≠ 0 → (∀ i, f.degreeOf i ≤ D) →
    supportSup_6 g ≤ factorialInProof_17 ((D + 1) ^ n) (supportSup_6 f)

def ComputableFactorialCondition_2 : Prop :=
  Computable₂ maxInProof_25 ∧ Computable₂ factorialInProof_17 ∧ Computable fun a : ℕ × ℕ × ℕ => factorialInProof_113 a.1 a.2.1 a.2.2

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
