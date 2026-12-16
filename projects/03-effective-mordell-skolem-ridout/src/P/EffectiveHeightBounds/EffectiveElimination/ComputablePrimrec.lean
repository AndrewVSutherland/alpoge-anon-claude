module
public import P.EffectiveHeightBounds.EffectiveElimination.ArithmeticAbelianHeightsCondition
public import P.EffectiveHeightBounds.EffectiveElimination.ArithmeticAbelianHeightsCondition2

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem primrecGtPow_4 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrecInProof_49 : Primrec dependentInProof_6 :=
  primrecGtPow_4.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)

theorem primrecInProof_77 : Primrec dependentInProof_4 :=
  Primrec.nat_mul.comp (Primrec.const 8)
    (primrecGtPow_4.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 3))

theorem primrecInProof_89 : Primrec dependentInProof_7 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (primrecGtPow_4.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 4))

theorem primrecInProof_54 : Primrec₂ dependentInProof_5 :=
  Primrec.nat_mul.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_add.comp (primrecInProof_89.comp Primrec.fst)
      Primrec.fst) (Primrec.const 1))

theorem primrecInProof_53 : Primrec₂ dependentInProof_3 :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (primrecInProof_89.comp Primrec.fst) Primrec.fst)
              (Primrec.const 1))
            primrecInProof_54)
          Primrec.snd)
        Primrec.snd))
    (Primrec.nat_mul.comp Primrec.snd Primrec.fst)

theorem computableInProof_58 {T : ℕ → ℕ} (hT : Computable T) :
    Computable₂ (dependentInProof_2 T) :=
  Primrec.nat_add.to_comp.comp Computable.snd
    (Primrec.nat_mul.to_comp.comp (hT.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp primrecInProof_54.to_comp (Computable.const 1)))

theorem computableInProof_84 {T C : ℕ → ℕ} (hT : Computable T)
    (hC : Computable C) : Computable₂ (dependentInProof T C) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd primrecInProof_53.to_comp)
      Computable.fst)
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp primrecInProof_54.to_comp (Computable.const 1))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.fst (hT.comp Computable.fst))
        (hC.comp Computable.fst)))

theorem arithmeticAbelianHeights_152 (h₁ : MvPolynomialVarsCondition_2)
    (h₂ : MvPolynomialDegreeOfCondition) (h₃ : MvPolynomialVarsCondition_3) (h₄ : ArithmeticAbelianHeightsCondition_170) :
    MvPolynomialAevalCondition_23 dependentInProof_6 dependentInProof_4 :=
  h₄ h₁ h₂ h₃

theorem primrecToComp_5 (h₁ : MvPolynomialVarsCondition_2)
    (h₂ : MvPolynomialDegreeOfCondition) (h₃ : MvPolynomialVarsCondition_3) (h₄ : ArithmeticAbelianHeightsCondition_170) :
    ComputableCondition_91 :=
  ⟨dependentInProof_6, dependentInProof_4, primrecInProof_49.to_comp,
    primrecInProof_77.to_comp, arithmeticAbelianHeights_152 h₁ h₂ h₃ h₄⟩

theorem arithmeticAbelianHeightsGt_3 (h₁ : MvPolynomialVarsCondition_2)
    (h₂ : MvPolynomialDegreeOfCondition) (h₃ : MvPolynomialVarsCondition_3) (h₄ : ArithmeticAbelianHeightsCondition_170)
    (h₅ : ArithmeticAbelianHeightsCondition_178) :
    PrimeSubfieldCondition_23 (dependentInProof_2 dependentInProof_6)
      (dependentInProof dependentInProof_6 dependentInProof_4) (fun _ _ => 0) :=
  h₅ _ _ (arithmeticAbelianHeights_152 h₁ h₂ h₃ h₄)

theorem computablePrimrec (h₁ : MvPolynomialVarsCondition_2)
    (h₂ : MvPolynomialDegreeOfCondition) (h₃ : MvPolynomialVarsCondition_3) (h₄ : ArithmeticAbelianHeightsCondition_170)
    (h₅ : ArithmeticAbelianHeightsCondition_178) : ComputableCondition_40 :=
  ⟨_, _, _, computableInProof_58 primrecInProof_49.to_comp,
    computableInProof_84 primrecInProof_49.to_comp
      primrecInProof_77.to_comp,
    (Primrec₂.const 0).to_comp,
    arithmeticAbelianHeightsGt_3 h₁ h₂ h₃ h₄ h₅⟩

end Arithmetic.AbelianHeights
