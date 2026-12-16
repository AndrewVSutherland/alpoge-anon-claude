module
public import P.ArithmeticVariants.ParameterDependence.LogIdeal

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl.MvPolynomialDenCondition

open MvPolynomial NumberField Height Module Arithmetic.SuperellipticCurves Arithmetic.V.EffectiveForm

def MvPolynomialBoundedDegreeCondition_12 : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (OverSpecOpensData k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, Bounded g (mvPolynomialInProof_606 (n := n) T E i)

def MvPolynomialTangentCondition_3 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), AevalPderivCondition T E ρ → ∃ v, TangentImpl (mvPolynomialInProof_606 T E) (inlInr_90 T ρ x) v

def MvPolynomialTangentCondition_2 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : ArithmeticExplicitInequalities_16 k n T → OverSpecOpensData k n T → L), AevalPderivCondition T E ρ →
    TangentImpl (mvPolynomialInProof_606 T E) (inlInr_90 T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      matrixDet_3 (inlInr_90 T ρ x) v (frameInProof_18 T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i, (x i - aevalIdentity_13 ρ (a i))⁻¹

def NumberFieldLogHeightCondition_14 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (inlInr_90 T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + logHeightInProof_4 ρ) + n * (k + 2) * finrank ℚ L

end Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl.MvPolynomialDenCondition
