module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeMvPolynomialCondition_43 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d ν : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), IsHomogeneousSquarefreeCondition d F → 3 ≤ d → 1 ≤ ν →
    (d + ν + 2) ^ 5 < p → WittDerivationOperator.SquarefreeCondition p 1 1 F → ¬ (p : ℤ) ∣ x * y * optionEquivLeftEqAeval_2 F x y →
    ∃ (E : ℝ) (B : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 2)),
      E ≤ (d + ν + 2) ^ 3 + Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ∧
      B ∈ submoduleDep p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) 1 (E - ((d + ν + 2) ^ 3 : ℕ)) ∧
      grpOver p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈ submoduleDep_2 p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) 1 E ∧
      grpOver p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈
        idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 2) 2 (wittVectorSubfield_2 p 2 F) ν ∧
      ev (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 2) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ![x, y])
        (grpOver p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ ((d + ν + 2) ^ 3) * B) ≠ 0

def PrimeMvPolynomialCondition_49 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : ArithmeticRothCarrier R → ℤ)
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n), 1 ≤ n → (∀ j, eval z (mvPolynomialInProof_121 F R j) = 0) →
    P ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) * submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k →
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier R => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P = 0

def PrimeMvPolynomialCondition_59 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)),
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (elimElimInr r F x y))
      (subfieldInProof_27 p n (r ^ 2 + 1) A) = ev (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ![x, y]) A

def AlgMinConditionCondition : Prop :=
  WittDerivationOperator.MvPolynomialDataCondition_10 → PrimeMvPolynomialCondition_43 → PrimeMvPolynomialCondition_34 → PrimeMvPolynomialCondition_31 → PrimeMvPolynomialCondition_28 → PrimeMvPolynomialCondition_49 → PrimeMvPolynomialCondition_59 → MinCondition_2 → PrimeNatAbsCondition → MinConditionNatAbsCondition →
    MvPolynomialIsHomogeneousCondition_33 → ∀ (d k r ν e h : ℕ), 3 ≤ d → 3 ≤ ν → (d + ν + 2) ^ 5 ≤ k → 8 * d * (d + 1) ≤ k → 2 ≤ r →
      (r ^ 2 + 1) * ((d + ν + 2) ^ 3 + e) ≤ k → Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e →
      MvPolynomialLogCondition_2 2 d k r ((d + ν + 2) ^ 3) h e ν

def SqrtCondition_17 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ h e ν : ℕ, ArithmeticRothCondition_9 2 d (factorialInProof_37 2 d t) (arithmeticRoth_23 2 d t) ((d + ν + 2) ^ 3) h e ν (κ + 1 / ((t : ℝ) + 1))
        (1 / ((t : ℝ) + 1)) ∧
      3 ≤ ν ∧ (d + ν + 2) ^ 5 ≤ factorialInProof_37 2 d t ∧ 8 * d * (d + 1) ≤ factorialInProof_37 2 d t ∧
      Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e

theorem sqrtCondition_6 (hN : SqrtCondition_17) (hA : AlgMinConditionCondition) (hB : WittDerivationOperator.MvPolynomialDataCondition_10) (hR : PrimeMvPolynomialCondition_43)
    (hS : PrimeMvPolynomialCondition_34) (hY : PrimeMvPolynomialCondition_31) (hE : PrimeMvPolynomialCondition_28) (hZImpl : PrimeMvPolynomialCondition_49) (hM : PrimeMvPolynomialCondition_59) (h1 : MinCondition_2)
    (h2 : PrimeNatAbsCondition) (h3 : MinConditionNatAbsCondition) (h4 : MvPolynomialIsHomogeneousCondition_33) : SqrtCondition_12 := by
  intro d t hd κ hκ hβ
  obtain ⟨h, e, ν, hG, hν, h5, h8Impl, he⟩ := hN d t hd κ hκ hβ
  exact ⟨_, h, e, ν, hG, hA hB hR hS hY hE hZImpl hM h1 h2 h3 h4 d _ _ ν e h hd hν h5 h8Impl hG.2.2.2.2.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.2.2.2.2.1 he⟩

end Arithmetic.Roth
